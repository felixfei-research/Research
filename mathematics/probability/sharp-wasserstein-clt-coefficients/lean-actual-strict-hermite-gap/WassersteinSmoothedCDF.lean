import WassersteinDensityLaw
import WassersteinQuantile

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal NNReal
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1100000

theorem cdf_measure_gaussian_mix (n : ℕ) (hn : 0<n) (x : ℝ) :
    normalizedSumLaw n (Iic x) =
    ∫⁻ y, gaussianReal 0 (1/2) (Iic (x-y)) ∂(residualLaw n) := by
  rw [normalizedSum_is_smoothed_residual n hn,Measure.conv,Measure.map_apply (by fun_prop) measurableSet_Iic,
    Measure.prod_apply_symm (measurableSet_Iic.preimage (by fun_prop))]
  congr 1
  funext y
  congr 1
  ext z
  change z+y ≤ x ↔ z ≤ x-y
  exact le_sub_iff_add_le |>.symm

theorem shiftedGaussian_monotoneBound (x y : ℝ) :
    0 ≤ (gaussianReal 0 (1/2)).real (Iic (x-y)) ∧
    (gaussianReal 0 (1/2)).real (Iic (x-y)) ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  exact (ENNReal.toReal_mono ENNReal.one_ne_top (by simpa only [measure_univ] using
      (measure_mono (Set.subset_univ (Iic (x-y))) : gaussianReal 0 (1/2) (Iic (x-y)) ≤
        gaussianReal 0 (1/2) univ))).trans_eq ENNReal.toReal_one

theorem cdf_real_gaussian_mix (n : ℕ) (hn : 0<n) (x : ℝ) :
    lawCDF n x =
    ∫ y, (gaussianReal 0 (1/2)).real (Iic (x-y)) ∂(residualLaw n) := by
  unfold lawCDF Measure.real
  rw [cdf_measure_gaussian_mix n hn]
  have hc : Monotone (fun z : ℝ => gaussianReal 0 (1/2) (Iic z)) :=
    fun z w h => measure_mono (Iic_subset_Iic.mpr h)
  have hm : Measurable (fun y : ℝ => gaussianReal 0 (1/2) (Iic (x-y))) :=
    hc.measurable.comp (by fun_prop)
  exact (integral_toReal hm.aemeasurable (Filter.Eventually.of_forall fun y => measure_lt_top _ _)).symm

end HermiteGap
