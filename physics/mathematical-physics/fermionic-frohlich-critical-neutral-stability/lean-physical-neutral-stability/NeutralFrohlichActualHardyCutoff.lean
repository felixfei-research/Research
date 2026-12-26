import NeutralFrohlichActualVoronoiProbe
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Actual compactly supported C¹ scalar cutoffs for the physical
three-dimensional Voronoi Hardy partition. A quadratic positive part
is enough: its lower bound on the half ball replaces the conventional
cutoff equal to one there. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology BigOperators RealInnerProductSpace
namespace NeutralFrohlichGram
def positiveSquare (t : ℝ) : ℝ := (max 0 t)^2

theorem positiveSquare_hasDerivAt (t : ℝ) :
    HasDerivAt positiveSquare (2 * max 0 t) t := by
  rcases lt_trichotomy t 0 with ht|rfl|ht
  · rw [max_eq_left ht.le]
    norm_num
    apply (hasDerivAt_const (x := t) (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds ht] with z hz
    simp [positiveSquare, max_eq_left hz.le]
  · norm_num
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have heq : (fun z : ℝ => z⁻¹ • (positiveSquare (0+z)-positiveSquare 0))
        = fun z => max 0 z := by
      funext z
      simp only [zero_add, positiveSquare, max_self, smul_eq_mul]
      norm_num
      by_cases hz : 0 < z
      · rw [max_eq_right hz.le]
        field_simp [hz.ne']
      · simp [max_eq_left (le_of_not_gt hz)]
    rw [heq]
    have ht : Tendsto (fun z : ℝ => max 0 z) (𝓝 0) (𝓝 (max 0 0)) :=
      (continuous_const.max continuous_id).continuousAt
    simpa only [max_self] using ht.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0:ℝ) ≤ 𝓝 0)
  · rw [max_eq_right ht.le]
    have h := (hasDerivAt_id t).pow 2
    apply (show HasDerivAt (fun z : ℝ => z^2) (2*t) t by
      simpa using h).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with z hz
    simp [positiveSquare, max_eq_right hz.le]

theorem positiveSquare_contDiff : ContDiff ℝ 1 positiveSquare := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (positiveSquare_hasDerivAt t).differentiableAt,?_⟩
  have heq : deriv positiveSquare = fun t => 2*max 0 t :=
    funext fun t => (positiveSquare_hasDerivAt t).deriv
  rw [heq]
  exact continuous_const.mul (continuous_const.max continuous_id)

def hardyCutoff (s : ℝ) (a x : PhysSpace) : ℝ :=
  positiveSquare (1-s⁻¹^2*‖x-a‖^2)

theorem hardyCutoff_nonneg (s : ℝ) (a x : PhysSpace) :
    0 ≤ hardyCutoff s a x := sq_nonneg _

theorem hardyCutoff_le_one (s : ℝ) (a x : PhysSpace) :
    hardyCutoff s a x ≤ 1 := by
  unfold hardyCutoff positiveSquare
  have h : max 0 (1-s⁻¹^2*‖x-a‖^2) ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (by positivity))
  nlinarith [le_max_left (0:ℝ) (1-s⁻¹^2*‖x-a‖^2)]

theorem hardyCutoff_contDiff (s : ℝ) (a : PhysSpace) :
    ContDiff ℝ 1 (hardyCutoff s a) :=
  positiveSquare_contDiff.comp (by
    have hn := (contDiff_id.sub contDiff_const : ContDiff ℝ 1 (fun x : PhysSpace => x-a)).norm_sq ℝ
    exact contDiff_const.sub (contDiff_const.mul hn))

theorem hardyCutoff_fderiv (s : ℝ) (a x : PhysSpace) :
    fderiv ℝ (hardyCutoff s a) x =
      (-4*s⁻¹^2*max 0 (1-s⁻¹^2*‖x-a‖^2)) • (innerSL ℝ (x-a)) := by
  have h0 : HasFDerivAt (fun y : PhysSpace => y-a)
      (ContinuousLinearMap.id ℝ PhysSpace) x := by simpa using (hasFDerivAt_id x).sub_const a
  have h1 := h0.norm_sq
  have h2 := (h1.const_mul (s⁻¹^2)).const_sub 1
  have h3 := (positiveSquare_hasDerivAt (1-s⁻¹^2*‖x-a‖^2)).comp_hasFDerivAt x h2
  change HasFDerivAt (hardyCutoff s a) _ x at h3
  rw [h3.fderiv]
  ext y
  simp [ContinuousLinearMap.smul_apply]
  ring

theorem hardyCutoff_half_lower (s : ℝ) (hs : 0<s) (a x : PhysSpace)
    (hx : dist x a ≤ s/2) : (1/2:ℝ) ≤ hardyCutoff s a x := by
  rw [dist_eq_norm] at hx
  have h1 : s⁻¹*‖x-a‖ ≤ 1/2 := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hs).2 (by linarith)
  have h0 : 0 ≤ s⁻¹*‖x-a‖ := by positivity
  unfold hardyCutoff positiveSquare
  rw [← mul_pow]
  have hm : (3/4:ℝ) ≤ max 0 (1-(s⁻¹*‖x-a‖)^2) :=
    le_trans (by nlinarith) (le_max_right _ _)
  nlinarith [le_max_left (0:ℝ) (1-(s⁻¹*‖x-a‖)^2)]

theorem hardyCutoff_zero_outside (s : ℝ) (hs : 0<s) (a x : PhysSpace)
    (hx : s ≤ dist x a) :
    hardyCutoff s a x = 0 ∧ fderiv ℝ (hardyCutoff s a) x = 0 := by
  rw [dist_eq_norm] at hx
  have h1 : 1 ≤ s⁻¹*‖x-a‖ := by
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hs).2 (by simpa using hx)
  have hz : max 0 (1-s⁻¹^2*‖x-a‖^2) = 0 := by
    apply max_eq_left
    rw [← mul_pow]
    nlinarith
  constructor
  · unfold hardyCutoff positiveSquare
    rw [hz]
    norm_num
  · rw [hardyCutoff_fderiv,hz]
    simp

theorem hardyCutoff_gradient_bound (s : ℝ) (hs : 0<s) (a x : PhysSpace) :
    ‖fderiv ℝ (hardyCutoff s a) x‖ ≤ 4*s⁻¹ := by
  by_cases hx : s ≤ dist x a
  · rw [(hardyCutoff_zero_outside s hs a x hx).2,norm_zero]
    positivity
  · have hx' : ‖x-a‖ ≤ s := le_of_lt (by simpa [dist_eq_norm] using lt_of_not_ge hx)
    have hMax : max 0 (1-s⁻¹^2*‖x-a‖^2) ≤ 1 :=
      max_le zero_le_one (sub_le_self _ (by positivity))
    have hm0 : 0 ≤ max 0 (1-s⁻¹^2*‖x-a‖^2) := le_max_left _ _
    rw [hardyCutoff_fderiv,norm_smul,innerSL_apply_norm,Real.norm_eq_abs]
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) hm0 : -4*s⁻¹^2*max 0 (1-s⁻¹^2*‖x-a‖^2) ≤ 0)]
    have h := mul_le_mul hMax hx' (norm_nonneg _) zero_le_one
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 4*s⁻¹^2 by positivity)
    calc
      _ = (4*s⁻¹^2)*(max 0 (1-s⁻¹^2*‖x-a‖^2)*‖x-a‖) := by ring
      _ ≤ (4*s⁻¹^2)*(1*s) := h'
      _ = _ := by field_simp [hs.ne']
end NeutralFrohlichGram
#print axioms NeutralFrohlichGram.positiveSquare_hasDerivAt
#print axioms NeutralFrohlichGram.positiveSquare_contDiff
#print axioms NeutralFrohlichGram.hardyCutoff_contDiff
#print axioms NeutralFrohlichGram.hardyCutoff_fderiv
#print axioms NeutralFrohlichGram.hardyCutoff_half_lower
#print axioms NeutralFrohlichGram.hardyCutoff_zero_outside
#print axioms NeutralFrohlichGram.hardyCutoff_gradient_bound
