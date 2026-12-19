import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
open scoped ComplexConjugate
namespace CriticalChargeJets

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- An operator-norm perturbation of a one-dimensional idempotent still has
one-dimensional range.  The coordinate used here is the physical unperturbed
eigenvector's linear evaluation. -/
theorem rank_one_coordinates
    (P0 P : H→L[ℂ] H) (ℓ : H→L[ℂ] ℂ) (φ : H)
    (h0 : ∀ y, P0 y=ℓ y • φ) (hP : ∀ y, P (P y)=P y)
    (hnear : ‖P-P0‖<1) (hφ : ℓ φ=1) :
    ℓ (P φ)≠0 ∧ ∀ y, P y=y → y=(ℓ y/ℓ (P φ)) • P φ := by
  have hinj (y : H) (hy : P y=y) (hz : ℓ y=0) : y=0 := by
    have hPy0 : P0 y=0 := by simp [h0,hz]
    have he := (P-P0).le_opNorm y
    simp only [ContinuousLinearMap.sub_apply,hy,hPy0,sub_zero] at he
    by_contra! hy0
    have hn : 0<‖y‖ := norm_pos_iff.2 hy0
    exact (not_le_of_gt (by nlinarith only [mul_lt_mul_of_pos_right hnear hn]) : ¬ ‖y‖≤_) he
  have hu : ℓ (P φ)≠0 := by
    intro he
    have hh := hinj _ (hP φ) he
    have hg := (P-P0).le_opNorm φ
    rw [ContinuousLinearMap.sub_apply,hh,h0 φ,hφ,one_smul,zero_sub,norm_neg] at hg
    have hne : φ≠0 := by rintro rfl; simp at hφ
    have hn := norm_pos_iff.2 hne
    nlinarith only [hg,mul_lt_mul_of_pos_right hnear hn]
  refine ⟨hu,fun y hy => ?_⟩
  let a := ℓ y/ℓ (P φ)
  let z := y-a • P φ
  have hfix : P z=z := by simp [z,hy,hP]
  have hz : ℓ z=0 := by simp [z,a,div_mul_cancel₀ _ hu]
  exact sub_eq_zero.1 (hinj z hfix hz)

theorem compressed_moment_rank_one
    (P0 P T : H→L[ℂ] H) (ℓ : H→L[ℂ] ℂ) (φ : H)
    (h0 : ∀ y, P0 y=ℓ y • φ) (hP : ∀ y, P (P y)=P y)
    (hnear : ‖P-P0‖<1) (hφ : ℓ φ=1)
    (hPT : ∀ y, P (T y)=T y) (hTP : ∀ y,T (P y)=T y) :
    ℓ (P φ)≠0 ∧ ∀ y, T y=(ℓ (T φ)/ℓ (P φ)) • P y := by
  obtain ⟨hN,hR⟩ := rank_one_coordinates P0 P ℓ φ h0 hP hnear hφ
  refine ⟨hN,fun y => ?_⟩
  have hp := hR (P y) (hP y)
  have ht := hR (T φ) (hPT φ)
  calc
    T y = T (P y) := (hTP y).symm
    _ = T ((ℓ (P y)/ℓ (P φ)) • P φ) := congrArg T hp
    _ = (ℓ (P y)/ℓ (P φ)) • T φ := by rw [map_smul,hTP]
    _ = (ℓ (P y)/ℓ (P φ)) • ((ℓ (T φ)/ℓ (P φ)) • P φ) :=
      congrArg (fun x : H => (ℓ (P y)/ℓ (P φ)) • x) ht
    _ = (ℓ (T φ)/ℓ (P φ)) • ((ℓ (P y)/ℓ (P φ)) • P φ) := by rw [smul_smul,smul_smul,mul_comm]
    _ = _ := congrArg (fun x : H => (ℓ (T φ)/ℓ (P φ)) • x) hp.symm

theorem projected_residual_controls_value (P : H→L[ℂ] H) {u r : H} {lam L : ℂ}
    (heq : P r=(lam-L) • P u) {c C : ℝ} (hc : 0<c) (hP : ‖P‖≤C)
    (hu : c≤‖P u‖) :
    ‖lam-L‖ ≤ (C/c)*‖r‖ := by
  have hp := P.le_opNorm r
  rw [heq,norm_smul] at hp
  have hh := (mul_le_mul_of_nonneg_left hu (norm_nonneg (lam-L))).trans
    (hp.trans (mul_le_mul_of_nonneg_right hP (norm_nonneg r)))
  have hd := (le_div_iff₀ hc).2 hh
  exact hd.trans_eq (by ring)

end CriticalChargeJets
