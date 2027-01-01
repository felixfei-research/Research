import RobinGradientEnergy
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal Interval
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 2000000
theorem local_smooth_point_gap {u : (Point dim)→ℝ} (hu : ContDiff ℝ 1 u)
    (y t : (Point dim)) :
    (u y-u (y-t))^2≤‖t‖^2*(∫ a in (0:ℝ)..1,gradientSq u (y-a • t)) := by
  let f (a : ℝ):=u (y-a • t)
  let df (a : ℝ):=fderiv ℝ u (y-a • t) (-t)
  have hC : Continuous (fun a : ℝ=>y-a • t) := by fun_prop
  have hf : Continuous f := hu.continuous.comp hC
  have hd : Continuous df := ((hu.continuous_fderiv (by norm_num)).comp hC).clm_apply continuous_const
  have hderiv (a : ℝ) : HasDerivAt f (df a) a := by
    have hg : HasDerivAt (fun a : ℝ=>y-a • t) (-t) a := by
      simpa using ((hasDerivAt_id a).smul_const t).const_sub y
    exact (hu.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt a hg
  have H := SharpSteklov.steklov_interval_FTC_gap (by norm_num : (0:ℝ)<1) f df hf hd hderiv
  simp only [f,one_smul,zero_smul,sub_zero,one_mul] at H
  rw [show (u (y-t)-u y)^2=(u y-u (y-t))^2 by ring] at H
  apply H.trans
  have hI : (∫ a in (0:ℝ)..1,(df a)^2)≤∫ a in (0:ℝ)..1,‖t‖^2*gradientSq u (y-a • t) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (hd.pow 2).intervalIntegrable _ _
    · exact (continuous_const.mul ((gradient_sq_continuous hu).comp hC)).intervalIntegrable _ _
    intro a ha
    simpa [df,norm_neg] using derivative_bound (-t) (fderiv ℝ u (y-a • t))
  rw [intervalIntegral.integral_const_mul] at hI
  exact hI
#print axioms local_smooth_point_gap
end RobinFull
