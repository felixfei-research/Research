import WassersteinSmoothedCDF
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1200000

def gaussRealCDF (v : ℝ≥0) (x : ℝ) := (gaussianReal 0 v).real (Iic x)

theorem gauss_pdf_cont (v : ℝ≥0) : Continuous (gaussianPDFReal 0 v) := by
  rw [gaussianPDFReal_def]
  fun_prop

theorem gauss_cdf_eq_integral (v : ℝ≥0) (hv : v≠0) (x : ℝ) :
    gaussRealCDF v x = ∫ y in Iic x, gaussianPDFReal 0 v y := by
  rw [gaussRealCDF,Measure.real,gaussianReal_apply_eq_integral 0 hv (Iic x),
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

theorem gauss_cdf_deriv (v : ℝ≥0) (hv : v≠0) (x : ℝ) :
    HasDerivAt (gaussRealCDF v) (gaussianPDFReal 0 v x) x := by
  have h := integrable_gaussianPDFReal 0 v
  have he (y : ℝ) : gaussRealCDF v y = gaussRealCDF v x + ∫ w in x..y, gaussianPDFReal 0 v w := by
    rw [gauss_cdf_eq_integral v hv y,gauss_cdf_eq_integral v hv x,
      ← intervalIntegral.integral_Iic_sub_Iic h.integrableOn h.integrableOn]
    ring
  rw [show gaussRealCDF v = fun y => gaussRealCDF v x + ∫ w in x..y, gaussianPDFReal 0 v w from funext he]
  exact (intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable) ((gauss_pdf_cont v).aestronglyMeasurable.stronglyMeasurableAtFilter)
    (gauss_pdf_cont v).continuousAt).const_add _

theorem halfGaussianBound (x : ℝ) :
    ‖gaussianPDFReal 0 (1/2) x‖ ≤ (Real.sqrt Real.pi)⁻¹ := by
  rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _),gaussianPDFReal_def]
  simp only [sub_zero,NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have e : 2*Real.pi*(1/2)=Real.pi := by ring
  rw [e]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg x)) (by norm_num)))

def trueDensity (n : ℕ) (x : ℝ) :=
  ∫ y, gaussianPDFReal 0 (1/2) (x-y) ∂(residualLaw n)

theorem actual_lawCDF_hasDerivAt (n : ℕ) (hn : 0<n) (x : ℝ) :
    HasDerivAt (lawCDF n) (trueDensity n x) x := by
  rw [show lawCDF n = fun z => ∫ y, (gaussianReal 0 (1/2)).real (Iic (z-y)) ∂(residualLaw n) from
    funext (cdf_real_gaussian_mix n hn)]
  let F (x y : ℝ) := gaussRealCDF (1/2) (x-y)
  let F' (x y : ℝ) := gaussianPDFReal 0 (1/2) (x-y)
  change HasDerivAt (fun z => ∫ y, F z y ∂residualLaw n) (∫ y, F' x y ∂residualLaw n) x
  have hFc (z : ℝ) : Continuous (F z) :=
    (show Continuous (gaussRealCDF (1/2)) from continuous_iff_continuousAt.mpr fun y =>
      (gauss_cdf_deriv _ (by norm_num) y).continuousAt).comp (continuous_const.sub continuous_id)
  have hFI : Integrable (F x) (residualLaw n) := by
    refine (integrable_const (1:ℝ)).mono' (hFc x).aestronglyMeasurable ?_
    apply Filter.Eventually.of_forall
    intro y
    exact (Real.norm_of_nonneg (shiftedGaussian_monotoneBound x y).1).trans_le
      (shiftedGaussian_monotoneBound x y).2
  have hfm : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (F z) (residualLaw n) :=
    Filter.Eventually.of_forall fun z => (hFc z).aestronglyMeasurable
  have hdm : AEStronglyMeasurable (F' x) (residualLaw n) :=
    ((gauss_pdf_cont _).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hdr : ∀ᵐ y ∂residualLaw n, ∀ z ∈ Metric.ball x 1, HasDerivAt (F · y) (F' z y) z := by
    apply Filter.Eventually.of_forall
    intro y z hz
    simpa [F,F'] using (gauss_cdf_deriv _ (by norm_num) (z-y)).comp z
      ((hasDerivAt_id z).sub_const y)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le zero_lt_one hfm hFI hdm
    (Filter.Eventually.of_forall fun y z _ => halfGaussianBound (z-y))
    (integrable_const ((Real.sqrt Real.pi)⁻¹)) hdr).2

end HermiteGap
