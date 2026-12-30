import ASEP1DLabIterAdjoint
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def realTaylorPolynomial (a:ℕ→ℝ) (n:ℕ) (d:ℝ):ℝ:=∑k∈Finset.range n,a k*d^k/(k.factorial:ℝ)
theorem realTaylorPolynomial_continuous (a:ℕ→ℝ) (n:ℕ):Continuous (realTaylorPolynomial a n):=by
  unfold realTaylorPolynomial
  apply continuous_finset_sum
  intro k hk
  fun_prop
theorem realTaylorPolynomial_succ_integral (a:ℕ→ℝ) (n:ℕ) (s t:ℝ):
    realTaylorPolynomial a (n+1) (t-s)=a 0+∫v in s..t,realTaylorPolynomial (fun k=>a (k+1)) n (v-s):=by
  unfold realTaylorPolynomial
  rw [Finset.sum_range_succ']
  have hI:∀k∈Finset.range n,IntervalIntegrable (fun v:ℝ=>a (k+1)*(v-s)^k/(k.factorial:ℝ)) volume s t:=
    fun k _=>(show Continuous (fun v:ℝ=>a (k+1)*(v-s)^k/(k.factorial:ℝ)) by fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_finset_sum hI]
  have he(k:ℕ):(∫v in s..t,a (k+1)*(v-s)^k/(k.factorial:ℝ))=a (k+1)*(t-s)^(k+1)/((k+1).factorial:ℝ):=by
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_shift_pow,Nat.factorial_succ,Nat.cast_mul,mul_inv]
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun k _=>he k)]
  simp
  ring
#print axioms realTaylorPolynomial_continuous
#print axioms realTaylorPolynomial_succ_integral
end
end ASEP1D
