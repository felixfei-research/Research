import WassersteinQuantileLp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap

theorem sine_char_im (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∫ x, Real.sin x ∂μ) = (charFun μ 1).im := by
  rw [charFun_apply_real]
  let f := fun x : ℝ => Complex.exp ((x:ℂ)*Complex.I)
  have hI : Integrable f μ := by
    refine (integrable_const (1:ℝ)).mono' (show Continuous f by unfold f; fun_prop).aestronglyMeasurable ?_
    exact .of_forall fun x => by simp [f,Complex.norm_exp,Complex.mul_re]
  simpa [f,Complex.exp_im,Complex.mul_re,Complex.mul_im] using (integral_im hI)

theorem scaled_sine_expectation :
    Tendsto (fun n => (∫ x, Real.sin x ∂normalizedSumLaw (n+1))/scale (n+1))
      atTop (𝓝 (-(hermiteA * Real.exp (-(1:ℝ)/2)))) := by
  have h := (cdfFourierErr_pointwise 1).comp (tendsto_add_atTop_nat 1)
  have H : Tendsto (fun n => cdfFourierErr (n+1) 1) atTop (𝓝 0) := by
    exact tendsto_zero_iff_norm_tendsto_zero.mpr h
  have HM := H.mul_const (iFreq 1)
  have HC := Complex.continuous_im.tendsto 0
  have E := HC.comp (show Tendsto (fun n => cdfFourierErr (n+1) 1 * iFreq 1) atTop (𝓝 0)
    by simpa using HM)
  have eq (n : ℕ) :
      (cdfFourierErr (n+1) 1 * iFreq 1).im =
      (∫ x, Real.sin x ∂normalizedSumLaw (n+1))/scale (n+1) + hermiteA * Real.exp (-(1:ℝ)/2) := by
    rw [cdfFourierErr,div_mul_cancel₀ _ (by simp [iFreq]),edgeDiff,sine_char_im]
    have hz : (scale (n+1)) ≠ 0 := (scale_pos _ (by omega)).ne'
    have hG : gaussChar 1 = (Real.exp (-(1:ℝ)/2):ℂ) := by
      rw [gaussChar,Complex.ofReal_exp]; norm_num
    have hCube : (Complex.I)^3 = -Complex.I := by
      rw [show (3:ℕ)=2+1 by decide,pow_add,Complex.I_sq,pow_one,neg_one_mul]
    rw [hG]
    simp only [edgeLeading,Complex.ofReal_one,one_mul,hCube,Complex.ofReal_mul,Complex.sub_im,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,Complex.one_im,Complex.neg_re,
      Complex.neg_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,mul_neg, mul_one,sub_neg_eq_add,
      Complex.div_ofReal_im]
    field_simp [hz]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    <;> ring
  have H' : Tendsto (fun n => (∫ x, Real.sin x ∂normalizedSumLaw (n+1))/scale (n+1) +
      hermiteA * Real.exp (-(1:ℝ)/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, eq, Complex.zero_im] using E
  simpa using H'.sub_const (hermiteA * Real.exp (-(1:ℝ)/2))

end HermiteGap
