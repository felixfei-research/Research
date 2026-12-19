import MZUnrestrictedDatumGraphReverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

open Set Filter MeasureTheory MZResidue IsUnifLocDoublingMeasure
open scoped Topology
noncomputable section
namespace MZFeedbackUnrestricted
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

theorem feedback_primitive_derivative_ae (f : ℝ → V) (hf : LocallyIntegrable f volume) :
    ∀ᵐ x ∂volume, HasDerivAt (fun u => ∫ t in (0:ℝ)..u,f t) (f x) x := by
  have hg (x y : ℝ) : IntervalIntegrable f volume x y :=
    intervalIntegrable_iff.mpr <|
      (hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have hvol {a b : ℝ} : ∫ t in Ioc a b, f t = ∫ t in Icc a b, f t :=
    integral_Icc_eq_integral_Ioc.symm
  filter_upwards [(vitaliFamily volume 1).ae_tendsto_average hf] with x hx
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine Filter.tendsto_congr' ?_ |>.mpr (hx.comp x.tendsto_Icc_vitaliFamily_left)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hle : y≤x := le_of_lt (show y<x from hy)
    simp [slope,average, intervalIntegral.integral_interval_sub_left, hg,
      intervalIntegral.integral_of_ge, hle,hvol,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]
    rw [← neg_sub,inv_neg,neg_smul,neg_neg]
  · refine Filter.tendsto_congr' ?_ |>.mpr (hx.comp x.tendsto_Icc_vitaliFamily_right)
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hle : x≤y := le_of_lt (show x<y from hy)
    simp [slope,average, intervalIntegral.integral_interval_sub_left, hg,
      intervalIntegral.integral_of_le, hle,hvol,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

#print axioms feedback_primitive_derivative_ae
end MZFeedbackUnrestricted
