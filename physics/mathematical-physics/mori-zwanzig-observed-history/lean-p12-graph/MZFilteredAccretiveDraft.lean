import MZResidueObserved
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic

open Matrix Set
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace MZResidue

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "M" => Matrix I I ℂ

theorem actualG_norm_image_le (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (z : ℂ) (hz : 0<z.re) (v : E) :
    ‖(actualG U J z).toEuclideanLin v‖ ≤ ‖semigroupLaplace U z (J v)‖ := by
  let w := (actualG U J z).toEuclideanLin v
  let r := semigroupLaplace U z (J v)
  have he : inner ℂ w w = inner ℂ (J w) r := actualG_action_pair U J hcont hc z hz w v
  have hb := (Complex.re_le_norm _).trans (norm_inner_le_norm (J w) r)
  rw [← he,J.norm_map] at hb
  change RCLike.re (inner ℂ w w) ≤ _ at hb
  rw [inner_self_eq_norm_sq] at hb
  change ‖w‖≤‖r‖
  by_contra! hn
  have hp : 0<‖w‖ := (norm_nonneg r).trans_lt hn
  nlinarith [mul_pos hp (sub_pos.mpr hn)]

theorem actualG_strong_real (U : ℝ → H →L[ℂ] H) (J : E →ₗᵢ[ℂ] H)
    (hcont : ∀ v, ContinuousOn (fun s => U s v) (Ici 0))
    (hc : ∀ s≥0,∀ v, ‖U s v‖≤‖v‖)
    (hu : ∀ t≥0,∀ s≥0,∀ v,U t (U s v)=U (t+s) v)
    (h0 : ∀ v,U 0 v=v) (z : ℂ) (hz : 0<z.re) (v : E) :
    z.re*‖(actualG U J z).toEuclideanLin v‖^2 ≤ (probe v (actualG U J z)).re := by
  have hb := actualG_norm_image_le U J hcont hc z hz v
  have he := semigroupLaplace_positive_energy U hcont hc hu h0 z hz (J v)
  change _≤(inner ℂ v ((actualG U J z).toEuclideanLin v)).re
  rw [actualG_action_pair U J hcont hc z hz, complex_inner_re_swap]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) hz.le).trans he

def shiftedInvMatrix (G : M) (z : ℂ) (ρ : ℝ) : M := G⁻¹ + ((ρ:ℂ)-z) • (1:M)
def filteredMatrix (G : M) (z : ℂ) (ρ : ℝ) : M := (shiftedInvMatrix G z ρ)⁻¹

theorem shiftedInvMatrix_strong (G : M) (z : ℂ) (ρ : ℝ) (hG : G.det≠0)
    (hbound : ∀ v : E, z.re*‖G.toEuclideanLin v‖^2 ≤ (probe v G).re)
    (x : E) : ρ*‖x‖^2 ≤ (probe x (shiftedInvMatrix G z ρ)).re := by
  let v := (G⁻¹).toEuclideanLin x
  have hg : G.toEuclideanLin v=x := by
    apply WithLp.ofLp_injective
    dsimp only [v]
    rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.ofLp_toEuclideanLin_apply,
      Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG),Matrix.one_mulVec]
  have hu := hbound v
  change _≤ (inner ℂ v (G.toEuclideanLin v)).re at hu
  rw [hg] at hu
  unfold shiftedInvMatrix
  rw [map_add,map_smul]
  have h1 : probe x (1:M) = ((‖x‖^2:ℝ):ℂ) := by
    change inner ℂ x ((1:M).toEuclideanLin x)=_
    have hId : (1:M).toEuclideanLin x = x := by
      apply WithLp.ofLp_injective
      rw [Matrix.ofLp_toEuclideanLin_apply, Matrix.one_mulVec]
    rw [hId, inner_self_eq_norm_sq_to_K]
    exact (Complex.ofReal_pow _ _).symm
  rw [h1]
  change _ ≤ ((inner ℂ x v) + ((ρ:ℂ)-z)*((‖x‖^2:ℝ):ℂ)).re
  simp only [Complex.add_re,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [complex_inner_re_swap x v]
  linarith

theorem shiftedInvMatrix_det_ne (G : M) (z : ℂ) (ρ : ℝ) (hρ : 0<ρ) (hG : G.det≠0)
    (hb : ∀ v : E, z.re*‖G.toEuclideanLin v‖^2 ≤ (probe v G).re) :
    (shiftedInvMatrix G z ρ).det≠0 := by
  apply ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp ?_)).ne_zero
  refine (LinearMap.ker_eq_bot.mp ?_ : Function.Injective (shiftedInvMatrix G z ρ).mulVecLin)
  rw [LinearMap.ker_eq_bot']
  intro a ha
  let v := WithLp.toLp 2 a
  have hact : (shiftedInvMatrix G z ρ).toEuclideanLin v=0 := by
    simpa [v,Matrix.toEuclideanLin_apply_piLp_toLp,ha]
  have hp := shiftedInvMatrix_strong G z ρ hG hb v
  change _ ≤ (inner ℂ v ((shiftedInvMatrix G z ρ).toEuclideanLin v)).re at hp
  rw [hact,inner_zero_right,Complex.zero_re] at hp
  have hsq := nonpos_of_mul_nonpos_right hp hρ
  apply WithLp.toLp_injective 2
  apply norm_eq_zero.mp
  nlinarith [sq_nonneg ‖v‖]

theorem filteredMatrix_norm_le (G : M) (z : ℂ) (ρ : ℝ) (hρ : 0<ρ) (hG : G.det≠0)
    (hb : ∀ v : E, z.re*‖G.toEuclideanLin v‖^2 ≤ (probe v G).re) :
    ‖filteredMatrix G z ρ‖ ≤ 1/ρ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  let v := (filteredMatrix G z ρ).toEuclideanLin x
  change ‖v‖ ≤ (1/ρ)*‖x‖
  have hunit : IsUnit (shiftedInvMatrix G z ρ).det :=
    isUnit_iff_ne_zero.mpr (shiftedInvMatrix_det_ne G z ρ hρ hG hb)
  have hv : (shiftedInvMatrix G z ρ).toEuclideanLin v=x := by
    apply WithLp.ofLp_injective
    simp only [v,filteredMatrix,Matrix.ofLp_toEuclideanLin_apply,Matrix.mulVec_mulVec]
    rw [Matrix.mul_nonsing_inv _ hunit,Matrix.one_mulVec]
  have he := shiftedInvMatrix_strong G z ρ hG hb v
  change _ ≤ (inner ℂ v ((shiftedInvMatrix G z ρ).toEuclideanLin v)).re at he
  rw [hv] at he
  have hb := he.trans ((Complex.re_le_norm _).trans (norm_inner_le_norm v x))
  rw [one_div_mul_eq_div,le_div_iff₀ hρ]
  by_contra! hn
  have hpos : 0<‖v‖ := by
    by_contra! h
    exact (not_lt_of_ge (norm_nonneg x)) (hn.trans_le (mul_nonpos_of_nonpos_of_nonneg h hρ.le))
  nlinarith [mul_pos hpos (sub_pos.mpr hn)]

#print axioms actualG_strong_real
#print axioms filteredMatrix_norm_le
end MZResidue
