import MZFilteredVectorLaplaceDraft

open MeasureTheory Set
open scoped Matrix.Norms.Elementwise FourierTransform ENNReal
noncomputable section
namespace MZResidue
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "E" => EuclideanSpace ℂ I
local notation "M" => Matrix I I ℂ

theorem matrix_action_analytic {A : ℂ → M} {v : ℂ → E} {z : ℂ}
    (hA : AnalyticAt ℂ A z) (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun w => (A w).toEuclideanLin (v w)) z := by
  let L := PiLp.continuousLinearEquiv 2 ℂ (fun _ : I => ℂ)
  have hL : AnalyticAt ℂ (fun w => L ((A w).toEuclideanLin (v w))) z := by
    apply analyticAt_pi_iff.mpr
    intro i
    change AnalyticAt ℂ (fun w => ∑ j : I, A w i j * v w j) z
    rw [← Finset.sum_fn]
    apply Finset.analyticAt_sum
    intro j _
    let P : E →L[ℂ] ℂ := EuclideanSpace.proj j
    have hp : AnalyticAt ℂ (fun w => v w j) z := by
      change AnalyticAt ℂ (P ∘ v) z
      exact (P.analyticAt (v z)).comp (f:=v) hv
    exact ((analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hA i)) j).mul hp
  have hl : AnalyticAt ℂ (L.symm : (I → ℂ) → E) (L ((A z).toEuclideanLin (v z))) :=
    L.symm.toContinuousLinearMap.analyticAt _
  exact (hl.comp (f := fun w : ℂ => L ((A w).toEuclideanLin (v w))) (x:=z) hL).congr
    (Filter.Eventually.of_forall fun w => L.symm_apply_apply ((A w).toEuclideanLin (v w)))

def lineRegularizer (δ : ℝ) (z : ℂ) : ℂ := ((1:ℂ)+(δ:ℂ)*z)⁻¹ ^ (4:ℕ)

theorem regularizer_norm_aux (δ : ℝ) (z : ℂ) (hδ : 0<δ) (hz : 0≤z.re) :
    max 1 (δ*‖z‖) ≤ ‖(1:ℂ)+(δ:ℂ)*z‖ := by
  have he : ‖(1:ℂ)+(δ:ℂ)*z‖^2 = 1+2*δ*z.re+δ^2*‖z‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re,Complex.mul_re,
      Complex.mul_im, Complex.add_im, Complex.one_re,Complex.one_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,zero_add,sub_zero]
    ring
  have ht : 0≤2*δ*z.re := by positivity
  have ho : 1≤‖(1:ℂ)+(δ:ℂ)*z‖ :=
    le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (norm_nonneg _) (by nlinarith [sq_nonneg δ, sq_nonneg ‖z‖, mul_nonneg (sq_nonneg δ) (sq_nonneg ‖z‖)])
  have hp : δ*‖z‖≤‖(1:ℂ)+(δ:ℂ)*z‖ :=
    le_of_pow_le_pow_left₀ (by norm_num : (2:ℕ)≠0) (norm_nonneg _) (by nlinarith [mul_pow δ ‖z‖ 2])
  exact max_le ho hp

theorem lineRegularizer_norm_le_one (δ : ℝ) (z : ℂ) (hδ : 0<δ) (hz : 0≤z.re) :
    ‖lineRegularizer δ z‖ ≤ 1 := by
  rw [lineRegularizer,norm_pow,norm_inv]
  have hp : 1 ≤ ‖(1:ℂ)+(δ:ℂ)*z‖ := (le_max_left _ _).trans (regularizer_norm_aux δ z hδ hz)
  simpa using pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_le_one_of_one_le₀ hp) 4

theorem lineRegularizer_norm_tail (δ : ℝ) (z : ℂ) (hδ : 0<δ) (hz : 0<z.re) :
    ‖lineRegularizer δ z‖ ≤ δ⁻¹^4/‖z‖^4 := by
  rw [lineRegularizer,norm_pow,norm_inv]
  have hz0 : z≠0 := fun he => by simp [he] at hz
  have hp : δ*‖z‖ ≤ ‖(1:ℂ)+(δ:ℂ)*z‖ := (le_max_right _ _).trans (regularizer_norm_aux δ z hδ hz.le)
  calc
    _ ≤ (δ*‖z‖)⁻¹^4 := pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
      (inv_anti₀ (by positivity) hp) _
    _ = _ := by rw [mul_inv_rev,mul_pow,inv_pow,div_eq_mul_inv,mul_comm]

theorem lineRegularizer_analytic (δ : ℝ) (z : ℂ) (hδ : 0<δ) (hz : 0≤z.re) :
    AnalyticAt ℂ (lineRegularizer δ) z := by
  have hp : 1≤‖(1:ℂ)+(δ:ℂ)*z‖ := (le_max_left _ _).trans (regularizer_norm_aux δ z hδ hz)
  have hzero : (1:ℂ)+(δ:ℂ)*z ≠0 := fun he => by norm_num [he] at hp
  exact ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).inv hzero).pow _

#print axioms lineRegularizer_norm_tail
#print axioms lineRegularizer_analytic
end MZResidue
