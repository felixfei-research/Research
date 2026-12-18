import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal NNReal
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 800000

theorem expOne_char (u : ℝ) :
    charFun (expMeasure 1) u = (1-(u:ℂ)*Complex.I)⁻¹ := by
  let a : ℂ := (u:ℂ)*Complex.I-1
  have ha : a.re < 0 := by simp [a]
  rw [charFun_apply_real]
  change (∫ x : ℝ, Complex.exp ((u:ℂ)*x*Complex.I) ∂(volume.withDensity (exponentialPDF 1))) = _
  have M : Measurable (exponentialPDF 1) := (measurable_exponentialPDFReal 1).ennreal_ofReal
  have Mt : ∀ᵐ x ∂(volume : Measure ℝ), exponentialPDF 1 x < ∞ :=
    Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul M Mt]
  have E (x : ℝ) :
      (exponentialPDF (1:ℝ) x).toReal • Complex.exp ((u:ℂ)*x*Complex.I) =
        (Ici 0).indicator (fun y : ℝ => Complex.exp (a*y)) x := by
    by_cases h : 0 ≤ x
    · rw [indicator_of_mem (show x ∈ Ici (0:ℝ) from h),exponentialPDF_of_nonneg h]
      simp only [one_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1
      simp only [a,Complex.ofReal_neg]
      ring
    · rw [indicator_of_notMem (show x ∉ Ici (0:ℝ) from h),exponentialPDF_of_neg (lt_of_not_ge h)]
      simp
  simp_rw [E]
  rw [integral_indicator measurableSet_Ici,Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  rw [integral_exp_mul_complex_Ioi ha]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,neg_div,one_div]
  rw [← inv_neg]
  congr 1
  dsimp [a]
  ring

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one

def centeredExp : Measure ℝ := (expMeasure 1).map (fun x => x + (-1))
def trueScalarLaw : Measure ℝ :=
  ((gaussianReal 0 1) ∗ centeredExp).map (fun x => (Real.sqrt 2)⁻¹ * x)

instance : IsProbabilityMeasure centeredExp := by
  unfold centeredExp
  exact Measure.isProbabilityMeasure_map (by fun_prop)
instance : IsProbabilityMeasure trueScalarLaw := by
  unfold trueScalarLaw
  exact Measure.isProbabilityMeasure_map (by fun_prop)

def trueConvolutionPower : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => trueScalarLaw ∗ trueConvolutionPower n

instance trueConvolutionPower_prob (n : ℕ) : IsProbabilityMeasure (trueConvolutionPower n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    letI := ih
    unfold trueConvolutionPower
    infer_instance

def normalizedSumLaw (n : ℕ) : Measure ℝ :=
  (trueConvolutionPower n).map (fun x => (Real.sqrt (n:ℝ))⁻¹ * x)

theorem trueScalar_char (u : ℝ) :
  charFun trueScalarLaw u =
    Complex.exp (-((u:ℂ)^2)/4) *
      (Complex.exp (-((u/Real.sqrt 2:ℝ):ℂ)*Complex.I) *
       (1-((u/Real.sqrt 2:ℝ):ℂ)*Complex.I)⁻¹) := by
  unfold trueScalarLaw centeredExp
  rw [charFun_map_mul,charFun_conv,charFun_gaussianReal,charFun_map_add_const,expOne_char]
  simp only [Complex.ofReal_one,NNReal.coe_one,Complex.ofReal_zero,
    mul_zero, zero_mul, zero_sub]
  have h₂ : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have h : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hv : ((Real.sqrt 2)⁻¹ * u : ℝ) = u/Real.sqrt 2 := by ring
  rw [hv]
  congr 1
  · congr 1
    push_cast
    have hc : ((Real.sqrt 2 : ℝ):ℂ)^2 = 2 := by exact_mod_cast h₂
    have hc' : ((Real.sqrt 2 : ℝ):ℂ) ≠ 0 := by exact_mod_cast h
    rw [div_pow,hc]
    ring
  · have he (v : ℝ) : inner ℝ (-1:ℝ) v = -v := by
      change v * (-1) = _
      ring
    rw [he]
    push_cast
    ring

theorem normalizedSum_char_power (n : ℕ) (u : ℝ) :
    charFun (normalizedSumLaw n) u =
      (charFun trueScalarLaw ((Real.sqrt (n:ℝ))⁻¹*u))^n := by
  have H (m : ℕ) (v : ℝ) : charFun (trueConvolutionPower m) v = (charFun trueScalarLaw v)^m := by
    induction m with
    | zero => simp [trueConvolutionPower]
    | succ m ih =>
      rw [trueConvolutionPower,charFun_conv,ih,pow_succ']
  rw [normalizedSumLaw,charFun_map_mul,H]

end HermiteGap
