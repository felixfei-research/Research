import SteklovWeakH1Equivalence
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal Interval
namespace SharpSteklov
set_option maxHeartbeats 2000000
theorem steklov_deriv_norm_bound (t : Plane) (A : Plane→L[ℝ]ℝ) :
    (A t)^2 ≤ 2*‖t‖^2*((A (EuclideanSpace.single (0:Fin 2) (1:ℝ)))^2+
      (A (EuclideanSpace.single (1:Fin 2) (1:ℝ)))^2) := by
  let x:=euclideanX t
  let y:=euclideanY t
  have hx : |x|≤‖t‖ := PiLp.norm_apply_le t 0
  have hy : |y|≤‖t‖ := PiLp.norm_apply_le t 1
  have hxx : x^2≤‖t‖^2:=by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hyy : y^2≤‖t‖^2:=by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
  let a:=A (EuclideanSpace.single (0:Fin 2) (1:ℝ))
  let b:=A (EuclideanSpace.single (1:Fin 2) (1:ℝ))
  have ha : (x*a)^2≤‖t‖^2*a^2:=by nlinarith only [mul_le_mul_of_nonneg_right hxx (sq_nonneg a)]
  have hb : (y*b)^2≤‖t‖^2*b^2:=by nlinarith only [mul_le_mul_of_nonneg_right hyy (sq_nonneg b)]
  conv_lhs => rw [←planeCart_reconstruct t,steklov_cart_basis,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change (x*a+y*b)^2≤2*‖t‖^2*(a^2+b^2)
  nlinarith [sq_nonneg (x*a-y*b)]

theorem steklov_local_smooth_point_gap {u : Plane→ℝ} (hu : ContDiff ℝ 1 u)
    (y t : Plane) :
    (u y-u (y-t))^2≤2*‖t‖^2*(∫ a in (0:ℝ)..1,steklovSmoothGradientSq u (y-a • t)) := by
  let f (a : ℝ):=u (y-a • t)
  let df (a : ℝ):=fderiv ℝ u (y-a • t) (-t)
  have hC : Continuous (fun a : ℝ=>y-a • t) := by fun_prop
  have hf : Continuous f := hu.continuous.comp hC
  have hd : Continuous df := ((hu.continuous_fderiv (by norm_num)).comp hC).clm_apply continuous_const
  have hderiv (a : ℝ) : HasDerivAt f (df a) a := by
    have hg : HasDerivAt (fun a : ℝ=>y-a • t) (-t) a := by
      simpa using ((hasDerivAt_id a).smul_const t).const_sub y
    exact (hu.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt a hg
  have H := steklov_interval_FTC_gap (by norm_num : (0:ℝ)<1) f df hf hd hderiv
  simp only [f,one_smul,zero_smul,sub_zero,one_mul] at H
  rw [show (u (y-t)-u y)^2=(u y-u (y-t))^2 by ring] at H
  apply H.trans
  have hI : (∫ a in (0:ℝ)..1,(df a)^2)≤∫ a in (0:ℝ)..1,2*‖t‖^2*steklovSmoothGradientSq u (y-a • t) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (hd.pow 2).intervalIntegrable _ _
    · exact (continuous_const.mul ((steklov_smooth_gradient_continuous hu).comp hC)).intervalIntegrable _ _
    intro a ha
    simpa [df,norm_neg] using steklov_deriv_norm_bound (-t) (fderiv ℝ u (y-a • t))
  rw [intervalIntegral.integral_const_mul] at hI
  exact hI
#print axioms steklov_deriv_norm_bound
#print axioms steklov_local_smooth_point_gap
end SharpSteklov
