import SteklovDilationAllL2
import SteklovIntervalFTCGap

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal Interval
namespace SharpSteklov

theorem steklov_diameter_deriv_bound (K : DiameterAlignedBody) {c z : Plane}
    (hc : c∈K.carrier) (hz : z∈K.carrier) (A : Plane→L[ℝ]ℝ) :
    (A (z-c))^2 ≤ 2*((A (EuclideanSpace.single (0:Fin 2) (1:ℝ)))^2+
      (A (EuclideanSpace.single (1:Fin 2) (1:ℝ)))^2) := by
  let x:=euclideanX (z-c)
  let y:=euclideanY (z-c)
  have hx : |x|≤1 := by
    have H:|x|≤‖z-c‖ := PiLp.norm_apply_le (z-c) 0
    exact H.trans (by rw [←dist_eq_norm]; exact K.diam_dist_bound hz hc)
  have hy : |y|≤1 := by
    have H:|y|≤‖z-c‖ := PiLp.norm_apply_le (z-c) 1
    exact H.trans (by rw [←dist_eq_norm]; exact K.diam_dist_bound hz hc)
  have hxx : x^2≤1:=by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hyy : y^2≤1:=by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg y) hy 2
  let a:=A (EuclideanSpace.single (0:Fin 2) (1:ℝ))
  let b:=A (EuclideanSpace.single (1:Fin 2) (1:ℝ))
  have ha : (x*a)^2≤a^2:=by nlinarith only [mul_le_mul_of_nonneg_right hxx (sq_nonneg a)]
  have hb : (y*b)^2≤b^2:=by nlinarith only [mul_le_mul_of_nonneg_right hyy (sq_nonneg b)]
  rw [←planeCart_reconstruct (z-c),steklov_cart_basis,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  change (x*a+y*b)^2≤2*(a^2+b^2)
  nlinarith [sq_nonneg (x*a-y*b)]

theorem steklov_dilation_smooth_point_gap (K : DiameterAlignedBody) {c z : Plane}
    (hc : c∈K.carrier) (hz : z∈K.carrier) {u : Plane→ℝ} (hu : ContDiff ℝ 1 u)
    {s : ℝ} (hs : s<1) :
    (u z-u (steklovDilation c s z))^2≤
      2*(1-s)*(∫ t in s..1,steklovSmoothGradientSq u (steklovDilation c t z)) := by
  let f (t : ℝ):=u (steklovDilation c t z)
  let df (t : ℝ):=fderiv ℝ u (steklovDilation c t z) (z-c)
  have hC : Continuous (fun t=>steklovDilation c t z) := by unfold steklovDilation;fun_prop
  have hf : Continuous f := hu.continuous.comp hC
  have hd : Continuous df := ((hu.continuous_fderiv (by norm_num)).comp hC).clm_apply continuous_const
  have hderiv (t : ℝ) : HasDerivAt f (df t) t := by
    have hg : HasDerivAt (fun t=>steklovDilation c t z) (z-c) t := by
      unfold steklovDilation
      simpa using ((hasDerivAt_id t).smul_const (z-c)).const_add c
    exact (hu.differentiable (by norm_num)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hg
  have H := steklov_interval_FTC_gap hs f df hf hd hderiv
  have he : steklovDilation c 1 z=z := by simp [steklovDilation]
  change (u (steklovDilation c 1 z)-u (steklovDilation c s z))^2≤_ at H
  rw [he] at H
  apply H.trans
  have hI : (∫ t in s..1,(df t)^2)≤∫ t in s..1,2*steklovSmoothGradientSq u (steklovDilation c t z) := by
    apply intervalIntegral.integral_mono_on hs.le
    · exact (hd.pow 2).intervalIntegrable _ _
    · exact (continuous_const.mul ((steklov_smooth_gradient_continuous hu).comp hC)).intervalIntegrable _ _
    intro t ht
    exact steklov_diameter_deriv_bound K hc hz _
  rw [intervalIntegral.integral_const_mul] at hI
  have HH := mul_le_mul_of_nonneg_left hI (sub_nonneg.mpr hs.le)
  linarith

#print axioms steklov_diameter_deriv_bound
#print axioms steklov_dilation_smooth_point_gap
end SharpSteklov
