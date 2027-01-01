import RobinCapsuleHalfModeBound
import RobinCapsuleSliceEstimates
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
open RobinInterval
set_option maxHeartbeats 1600000
theorem cap_scalar_reflect_integral (f:ℝ→ℝ):
    (∫ x in Ioo (0:ℝ) 1,f (-x))=∫ x in Ioo (-1:ℝ) 0,f x := by
  rw [←integral_Ioc_eq_integral_Ioo,←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le zero_le_one,
      ←intervalIntegral.integral_of_le (by norm_num:(-1:ℝ)≤0),intervalIntegral.integral_comp_neg,neg_zero]
theorem cap_odd_scalar_lower {β:ℝ} (hβ:0<β) {p:ℝ→ℝ} (hp:ContDiff ℝ 1 p) (h0:p 0=0):
    (oddRoot β)^2*capScalarMass 1 p≤capScalarForm 1 β p := by
  let q:=fun x:ℝ=>p (-x)
  have hq:ContDiff ℝ 1 q:=hp.comp contDiff_id.neg
  have hq0:q 0=0:=by simpa [q] using h0
  have HL:=cap_odd_half_lower hβ hq hq0
  have HR:=cap_odd_half_lower hβ hp h0
  have hD (x:ℝ):deriv q x= -(deriv p (-x)):=by
    have H:=((hp.differentiable (by simp) (-x)).hasDerivAt.comp x ((hasDerivAt_id x).neg)).deriv
    convert H using 1 <;> simp [q,Function.comp_def]
  have E1:(∫ x in Ioo (0:ℝ) 1,q x^2)=∫ x in Ioo (-1:ℝ) 0,p x^2:=cap_scalar_reflect_integral (fun x=>p x^2)
  have E2:(∫ x in Ioo (0:ℝ) 1,(deriv q x)^2)=∫ x in Ioo (-1:ℝ) 0,(deriv p x)^2:=by
    simp_rw [hD,neg_sq]
    exact cap_scalar_reflect_integral (fun x=>(deriv p x)^2)
  rw [E1,E2] at HL
  have hMass:=cap_adjacent_Ioo (by norm_num:(-1:ℝ)<0) zero_lt_one (hp.continuous.pow 2)
  have hGrad:=cap_adjacent_Ioo (by norm_num:(-1:ℝ)<0) zero_lt_one ((hp.continuous_deriv (by simp)).pow 2)
  unfold capScalarMass capScalarForm
  change _≤_ at HL
  have E3:q 1=p (-1):=rfl
  rw [E3] at HL
  nlinarith only [HL,HR,hMass,hGrad]
#print axioms cap_scalar_reflect_integral
#print axioms cap_odd_scalar_lower
end RobinFull
