import ASEP1DAmbientMeanDynkin
import ASEP1DTaylorCoefficient
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem integral_shift_pow (s t:ℝ) (n:ℕ):
    (∫v in s..t,(v-s)^n)=(t-s)^(n+1)/(n+1:ℝ):=by
  have H:=intervalIntegral.integral_comp_add_left (a:=0) (b:=t-s) (fun v:ℝ=>(v-s)^n) s
  simp only [add_zero,add_sub_cancel] at H
  have H':s+(t-s)=t:=by ring
  rw [←H]
  simp only [add_sub_cancel_left]
  rw [integral_pow,zero_pow (by omega:n+1≠0),sub_zero]
theorem integral_abs_power_bound (s t:ℝ) (hst:s≤t) (f:ℝ→ℝ) (hI:IntervalIntegrable f volume s t) (A:ℝ) (n:ℕ)
    (h:∀v∈Set.Icc s t,|f v|≤A*(v-s)^n):
    |∫v in s..t,f v|≤A*(t-s)^(n+1)/(n+1:ℝ):=by
  apply (intervalIntegral.abs_integral_le_integral_abs hst).trans
  have hP:Continuous (fun v:ℝ=>A*(v-s)^n):=by fun_prop
  calc
    _≤∫v in s..t,A*(v-s)^n:=intervalIntegral.integral_mono_on hst hI.abs (hP.intervalIntegrable _ _) h
    _=_:=by rw [intervalIntegral.integral_const_mul,integral_shift_pow];ring
#print axioms integral_shift_pow
#print axioms integral_abs_power_bound
end
end ASEP1D
