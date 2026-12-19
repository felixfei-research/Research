import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Tactic
namespace CriticalChargeJets

variable {𝔅 : Type*} [NormedRing 𝔅] [NormOneClass 𝔅] [CompleteSpace 𝔅]

theorem neumann_difference_norm (b : 𝔅) (hb : ‖b‖≤(1:ℝ)/2) :
    ‖Ring.inverse (1-b)-1‖ ≤ 2*‖b‖ := by
  have ht : ‖b‖<1 := by linarith
  let N := Ring.inverse (1-b)
  have he : N*(1-b)=1 := by
    dsimp [N]
    rw [NormedRing.inverse_one_sub _ ht]
    change (↑(Units.oneSub b ht)⁻¹ : 𝔅) * (↑(Units.oneSub b ht):𝔅)=1
    exact Units.inv_mul _
  have hh : N-1=N*b := by
    rw [mul_sub,mul_one] at he
    exact sub_eq_iff_eq_add.2 ((sub_eq_iff_eq_add.1 he).trans (add_comm _ _))
  have hN : N=1+N*b := by
    have hg := sub_eq_iff_eq_add.1 hh
    exact hg.trans (add_comm _ _)
  have hk : ‖N‖≤1+‖N‖*‖b‖ := calc
    _ = ‖1+N*b‖ := congrArg norm hN
    _ ≤ ‖(1:𝔅)‖+‖N*b‖ := norm_add_le _ _
    _ ≤ _ := by rw [norm_one]; exact add_le_add_left (norm_mul_le _ _) _
  have h2 : ‖N‖≤2 := by
    have h := mul_le_mul_of_nonneg_left hb (norm_nonneg N)
    linarith
  change ‖N-1‖≤_
  rw [hh]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg b))

variable [NormedAlgebra ℂ 𝔅]

noncomputable def sandwichedResolvent (L B D : 𝔅) (z : ℂ) :=
    L*B*Ring.inverse (1-z • (D*B))*L

theorem sandwiched_resolvent_difference (L B D : 𝔅) (z : ℂ)
    (hsmall : ‖z‖*‖D‖*‖B‖≤(1:ℝ)/2) :
    ‖sandwichedResolvent L B D z-L*B*L‖ ≤
      2*‖L‖^2*‖D‖*‖B‖^2*‖z‖ := by
  have he : ‖z • (D*B)‖≤(1:ℝ)/2 := by
    rw [norm_smul]
    exact ((mul_le_mul_of_nonneg_left (norm_mul_le D B) (norm_nonneg z)).trans_eq
      (by ring)).trans hsmall
  have hN := neumann_difference_norm (z • (D*B)) he
  unfold sandwichedResolvent
  rw [← sub_mul,← mul_sub_one]
  calc
    _ ≤ (‖L‖*‖B‖)*(2*‖z • (D*B)‖)*‖L‖ := by
      refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine (norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) hN (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ ≤ _ := by
      rw [norm_smul]
      have hh := norm_mul_le D B
      have hr : 0≤‖L‖*‖B‖*‖z‖*‖L‖ := by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hh hr]

end CriticalChargeJets
