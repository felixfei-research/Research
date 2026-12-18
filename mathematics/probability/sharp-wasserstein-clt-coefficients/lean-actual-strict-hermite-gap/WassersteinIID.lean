import WassersteinActualLaw
import Mathlib.MeasureTheory.Integral.Pi

open scoped MeasureTheory ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 800000

def iidSum (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => trueScalarLaw)).map (fun x => ∑ i, x i)

instance iidSum_prob (n : ℕ) : IsProbabilityMeasure (iidSum n) := by
  unfold iidSum
  exact Measure.isProbabilityMeasure_map (by fun_prop)

theorem iid_matches_convolution (n : ℕ) : iidSum n = trueConvolutionPower n := by
  apply Measure.ext_of_charFun
  funext u
  have H (k : ℕ) : charFun (trueConvolutionPower k) u = (charFun trueScalarLaw u)^k := by
    induction k with
    | zero => simp [trueConvolutionPower]
    | succ k ih => rw [trueConvolutionPower,charFun_conv,ih,pow_succ']
  rw [H,iidSum,charFun_apply_real,integral_map (by fun_prop) (by fun_prop),charFun_apply_real]
  have e (x : Fin n → ℝ) :
      Complex.exp ((u:ℂ)*((∑ i, x i : ℝ):ℂ)*Complex.I) =
        ∏ i, Complex.exp ((u:ℂ)*x i*Complex.I) := by
    rw [← Complex.exp_sum,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul]
  simp_rw [e]
  simpa using integral_fintype_prod_eq_pow
    (fun x : ℝ => Complex.exp ((u:ℂ)*x*Complex.I)) (μ := trueScalarLaw) (ι := Fin n)

end HermiteGap
