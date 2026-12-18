import WassersteinHermiteRankConclusionDraft
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace WassersteinHermite
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def gaussianShape (c : ℝ≥0) (x : E) : ℝ≥0 := c * ⟨Real.exp (-(‖x‖^2)/2), (Real.exp_pos _).le⟩

theorem gaussianShape_continuous (c : ℝ≥0) : Continuous (gaussianShape c : E → ℝ≥0) := by
  exact continuous_const.mul ((by fun_prop : Continuous (fun x : E => Real.exp (-(‖x‖^2)/2))).subtype_mk _)

theorem gaussianShape_pos (c : ℝ≥0) (hc : 0<c) (x : E) : 0 < gaussianShape c x :=
  mul_pos hc (Real.exp_pos _)

theorem gaussianShape_moment 
    (c : ℝ≥0) (a : ℝ) (ha : 0≤a) :
    Integrable (fun x : E => (1+‖x‖)^a) ((volume : Measure E).withDensity fun x=>gaussianShape c x) := by
  rw [integrable_withDensity_iff_integrable_smul (gaussianShape_continuous c).measurable]
  have hg := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (1:ℂ)/4) (by norm_num [Complex.div_re]) (0:ℂ) (0:E)).norm
  have hreal : Integrable (fun x : E => Real.exp (-(‖x‖^2)/4)) := by
    convert hg using 2 with x
    simp [Complex.norm_exp,Complex.mul_re,← Complex.ofReal_pow]
    congr 1
    ring
  refine ((hreal.const_mul ((c:ℝ)*Real.exp (a^2))).mono' ?_ ?_)
  · exact ((NNReal.continuous_coe.comp (gaussianShape_continuous c)).mul
      ((continuous_const.add continuous_norm).rpow_const (fun x => Or.inl (by positivity)))).aestronglyMeasurable
  filter_upwards [] with x
  change ‖(c:ℝ)*Real.exp (-(‖x‖^2)/2)*(1+‖x‖)^a‖ ≤
    (c:ℝ)*Real.exp (a^2)*Real.exp (-(‖x‖^2)/4)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [mul_assoc,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ c.coe_nonneg
  rw [Real.rpow_def_of_pos (by positivity),←Real.exp_add,Real.exp_le_exp]
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+‖x‖)
  have hb := mul_le_mul_of_nonneg_right hlog ha
  nlinarith [sq_nonneg (a-‖x‖/2)]
#print axioms gaussianShape_moment
end WassersteinHermite
