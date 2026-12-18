import WassersteinIID
import WassersteinEdgeworthEnvelope

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal NNReal BigOperators
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 900000

local instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one

def exponentialSum (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => expMeasure 1)).map (fun x => ∑ i, x i)

instance exponentialSum_prob (n : ℕ) : IsProbabilityMeasure (exponentialSum n) := by
  unfold exponentialSum
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem exponentialSum_char (n : ℕ) (u : ℝ) :
    charFun (exponentialSum n) u = ((1-(u:ℂ)*Complex.I)⁻¹)^n := by
  rw [← expOne_char u]
  rw [exponentialSum,charFun_apply_real,integral_map (by fun_prop) (by fun_prop),charFun_apply_real]
  have e (x : Fin n → ℝ) :
      Complex.exp ((u:ℂ)*((∑ i, x i : ℝ):ℂ)*Complex.I) =
        ∏ i, Complex.exp ((u:ℂ)*x i*Complex.I) := by
    rw [← Complex.exp_sum,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  simp_rw [e]
  simpa using integral_fintype_prod_eq_pow
    (fun x : ℝ => Complex.exp ((u:ℂ)*x*Complex.I)) (μ := expMeasure 1) (ι := Fin n)

def residualLaw (n : ℕ) : Measure ℝ :=
  ((exponentialSum n).map (fun x => x + (-n:ℝ))).map (fun x => (scale n/Real.sqrt 2)*x)

instance residualLaw_prob (n : ℕ) : IsProbabilityMeasure (residualLaw n) := by
  unfold residualLaw
  letI : IsProbabilityMeasure ((exponentialSum n).map (fun x => x+(-n:ℝ))) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem residual_char (n : ℕ) (u : ℝ) :
    charFun (residualLaw n) u =
      (Complex.exp (-freqStep n u)*(1-freqStep n u)⁻¹)^n := by
  rw [residualLaw,charFun_map_mul,charFun_map_add_const,exponentialSum_char,mul_pow,←Complex.exp_nat_mul]
  have fe : ((scale n/Real.sqrt 2*u:ℝ):ℂ)*Complex.I = freqStep n u := by
    unfold freqStep
    push_cast
    ring
  rw [fe,mul_comm ((1-freqStep n u)⁻¹ ^ n)]
  congr 2
  have E : inner ℝ (-(n:ℝ)) (scale n / Real.sqrt 2 * u) =
      -(n:ℝ) * (scale n / Real.sqrt 2 * u) := by
    change (scale n / Real.sqrt 2 * u) * (-(n:ℝ)) = _
    ring
  rw [E,freqStep]
  push_cast
  ring

theorem normalizedSum_is_smoothed_residual (n : ℕ) (hn : 0<n) :
    normalizedSumLaw n = (gaussianReal 0 (1/2)) ∗ residualLaw n := by
  haveI : IsProbabilityMeasure (normalizedSumLaw n) := by
    unfold normalizedSumLaw
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_charFun
  funext u
  rw [normalized_closed_char n hn u,charFun_conv,residual_char,charFun_gaussianReal]
  norm_num
  left
  congr 1
  ring

end HermiteGap
