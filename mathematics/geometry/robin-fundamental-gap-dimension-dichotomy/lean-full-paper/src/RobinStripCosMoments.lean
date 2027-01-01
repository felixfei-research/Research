import RobinStripProfileReadout
import RobinFiberEndpointMean
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff Interval
namespace RobinFull
set_option maxHeartbeats 1100000
theorem strip_cos_smooth (k:ℝ):ContDiff ℝ ∞ (stripCos k):=by unfold stripCos;fun_prop
theorem strip_cos_endpoints (k:ℝ):stripCos k 0=cos (k/2) ∧ stripCos k 1=cos (k/2):=by
  unfold stripCos
  rw [show k*(0-1/2) = -(k/2) by ring,cos_neg,show k*(1-1/2)=k/2 by ring]
  exact ⟨rfl,rfl⟩
theorem strip_cos_cross_zero (k:ℝ):(∫ y in Ioo (0:ℝ) 1,stripCos k y*deriv (stripCos k) y)=0 := by
  have h:=strip_cos_smooth k
  have hD (t:ℝ):HasDerivAt (fun y=>(stripCos k y)^2/2) (stripCos k t*deriv (stripCos k) t) t:=by
    convert (((h.differentiable (by simp) t).hasDerivAt.pow 2).div_const 2) using 1
    ring
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>hD t)
    ((h.continuous.mul (h.continuous_deriv (by simp))).intervalIntegrable (μ:=volume) 0 1)
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,(strip_cos_endpoints k).1,(strip_cos_endpoints k).2,sub_self] at H
  exact H
theorem strip_cos_endpoint_moment (k:ℝ):
    (∫ y in Ioo (0:ℝ) 1,(2*y-1)*deriv (stripCos k) y)=2*cos (k/2)-2*(∫ y in Ioo (0:ℝ) 1,stripCos k y):=by
  have H:=slice_endpoint_mean_identity (by norm_num : (0:ℝ)<1) ((strip_cos_smooth k).of_le (by simp))
  rw [(strip_cos_endpoints k).1,(strip_cos_endpoints k).2] at H
  norm_num at H
  linarith
#print axioms strip_cos_smooth
#print axioms strip_cos_endpoints
#print axioms strip_cos_cross_zero
#print axioms strip_cos_endpoint_moment
end RobinFull
