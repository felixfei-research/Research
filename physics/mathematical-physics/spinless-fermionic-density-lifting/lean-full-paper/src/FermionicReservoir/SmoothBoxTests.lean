import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic

/-!
# Actual smooth compact tests recovering scalar interval integrals

Specialized to ℝ to avoid the much larger manifold distribution package.
The smoothing functions, compact support, boundedness, pointwise limit
and integration limit are constructed. This is an input to weak
derivative uniqueness, not weak-H¹ axis regularity by itself.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace FermionicReservoir

noncomputable def smoothIntervalTest (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.smoothTransition (((n : ℝ) + 1) * (x - a)) *
  Real.smoothTransition (((n : ℝ) + 1) * (b - x))

theorem smoothIntervalTest_nonneg (a b : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ smoothIntervalTest a b n x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem smoothIntervalTest_le_one (a b : ℝ) (n : ℕ) (x : ℝ) :
    smoothIntervalTest a b n x ≤ 1 := by
  unfold smoothIntervalTest
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

theorem smoothIntervalTest_contDiff (a b : ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (smoothIntervalTest a b n) := by
  unfold smoothIntervalTest
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul
    (contDiff_id.sub contDiff_const))).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul
        (contDiff_const.sub contDiff_id)))

theorem smoothIntervalTest_eq_zero_of_notMem {a b : ℝ} (n : ℕ) {x : ℝ}
    (hx : x ∉ Ioo a b) : smoothIntervalTest a b n x = 0 := by
  have hn : 0 ≤ (n : ℝ) + 1 := by positivity
  by_cases h : a < x
  · have hx' : b ≤ x := le_of_not_gt (fun hb => hx ⟨h, hb⟩)
    rw [smoothIntervalTest,
      Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr hx')),
      mul_zero]
  · have hx' : x ≤ a := le_of_not_gt h
    rw [smoothIntervalTest,
      Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hn (sub_nonpos.mpr hx')),
      zero_mul]

theorem smoothIntervalTest_hasCompactSupport (a b : ℝ) (n : ℕ) :
    HasCompactSupport (smoothIntervalTest a b n) := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
  intro x hx
  have h : x ∈ Ioo a b := by
    by_contra hz
    exact hx (smoothIntervalTest_eq_zero_of_notMem n hz)
  exact Ioo_subset_Icc_self h

theorem smoothIntervalTest_eventually_one {a b x : ℝ} (hx : x ∈ Ioo a b) :
    ∀ᶠ n : ℕ in atTop, smoothIntervalTest a b n x = 1 := by
  have ha : 0 < x - a := sub_pos.mpr hx.1
  have hb : 0 < b - x := sub_pos.mpr hx.2
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1/(x-a)) (1/(b-x)))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hc : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hA : 1/(x-a) ≤ (n : ℝ)+1 := by
    linarith [le_max_left (1/(x-a)) (1/(b-x))]
  have hB : 1/(b-x) ≤ (n : ℝ)+1 := by
    linarith [le_max_right (1/(x-a)) (1/(b-x))]
  rw [smoothIntervalTest,
    Real.smoothTransition.one_of_one_le ((div_le_iff₀ ha).mp hA),
    Real.smoothTransition.one_of_one_le ((div_le_iff₀ hb).mp hB), mul_one]

theorem integral_smoothIntervalTest_tendsto (a b : ℝ) (F : ℝ → ℝ)
    (hF : LocallyIntegrable F volume) :
    Tendsto (fun n : ℕ => ∫ x, smoothIntervalTest a b n x * F x) atTop
      (𝓝 (∫ x in Ioo a b, F x)) := by
  rw [← integral_indicator measurableSet_Ioo]
  let bound := (Icc a b).indicator (fun x => ‖F x‖)
  apply tendsto_integral_of_dominated_convergence bound
  · intro n
    exact (smoothIntervalTest_contDiff a b n).continuous.aestronglyMeasurable.mul
      hF.aestronglyMeasurable
  · rw [integrable_indicator_iff measurableSet_Icc]
    exact (hF.integrableOn_isCompact isCompact_Icc).norm
  · intro n
    filter_upwards with x
    by_cases hx : x ∈ Icc a b
    · change ‖smoothIntervalTest a b n x * F x‖ ≤
        (Icc a b).indicator (fun y => ‖F y‖) x
      rw [indicator_of_mem hx, norm_mul, Real.norm_eq_abs (smoothIntervalTest a b n x),
        abs_of_nonneg (smoothIntervalTest_nonneg a b n x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (smoothIntervalTest_le_one a b n x)
    · have ho : x ∉ Ioo a b := fun h => hx (Ioo_subset_Icc_self h)
      simp [bound, indicator_of_notMem hx, smoothIntervalTest_eq_zero_of_notMem n ho]
  · filter_upwards with x
    by_cases hx : x ∈ Ioo a b
    · rw [indicator_of_mem hx]
      apply tendsto_const_nhds.congr'
      filter_upwards [smoothIntervalTest_eventually_one hx] with n hn
      simp [hn]
    · rw [indicator_of_notMem hx]
      simp only [smoothIntervalTest_eq_zero_of_notMem _ hx, zero_mul]
      exact tendsto_const_nhds

theorem interval_integral_eq_zero_of_smooth_tests (F : ℝ → ℝ)
    (hF : LocallyIntegrable F volume)
    (hTest : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x * F x) = 0) (a b : ℝ) :
    (∫ x in Ioo a b, F x) = 0 := by
  have hlim := integral_smoothIntervalTest_tendsto a b F hF
  have hzero (n : ℕ) : (∫ x, smoothIntervalTest a b n x * F x) = 0 :=
    hTest _ (smoothIntervalTest_contDiff a b n) (smoothIntervalTest_hasCompactSupport a b n)
  simp_rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end FermionicReservoir
