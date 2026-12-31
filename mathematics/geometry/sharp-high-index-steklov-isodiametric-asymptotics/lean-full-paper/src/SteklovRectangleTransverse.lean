import SteklovStripProfileMinimum
import SteklovIntervalFTCGap
noncomputable section
open Real Set MeasureTheory
open scoped Interval
namespace SharpSteklov
set_option maxHeartbeats 2000000
theorem steklov_transverse_ground_bound {h : ℝ} (hh : 0<h) (q : ℝ)
    (f g : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g) (hD : ∀ y,HasDerivAt f (g y) y) :
    q*evenRatio (q*h)*(f 0^2+f (2*h)^2) ≤ ∫ y in (0:ℝ)..2*h,g y^2+q^2*f y^2 := by
  let A (y : ℝ):=q*evenRatio (q*(y-h))
  let B (y : ℝ):=q^2/(Real.cosh (q*(y-h)))^2
  have hA : Continuous A:=continuous_const.mul (evenRatio_continuous.comp (by fun_prop))
  have hB : Continuous B:=continuous_const.div ((Real.continuous_cosh.comp (by fun_prop)).pow 2)
    (fun _=>pow_ne_zero _ (Real.cosh_pos _).ne')
  have hDA (y : ℝ) : HasDerivAt A (B y) y := by
    have H:=((hasDerivAt_evenRatio (q*(y-h))).comp y (((hasDerivAt_id y).sub_const h).const_mul q)).const_mul q
    convert H using 1
    unfold B
    ring
  have hAB (y : ℝ) : B y + A y^2=q^2 := by
    unfold B A evenRatio
    have hC := Real.cosh_pos (q*(y-h))
    field_simp [hC.ne']
    have H:=congrArg (fun b : ℝ=>q^2*b) (Real.cosh_sq_sub_sinh_sq (q*(y-h)))
    nlinarith only [H]
  let F (y : ℝ):=A y*f y^2
  have hDF (y : ℝ) : HasDerivAt F (B y*f y^2+2*A y*f y*g y) y := by
    convert (hDA y).mul ((hD y).pow 2) using 1 <;> simp only [Pi.pow_apply] <;> ring
  have hDC : Continuous (fun y=>B y*f y^2+2*A y*f y*g y) :=
    (hB.mul (hf.pow 2)).add ((((continuous_const.mul hA).mul hf).mul hg))
  have HFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _=>hDF y) (hDC.intervalIntegrable 0 (2*h))
  have hC1 : Continuous (fun y=>g y^2+q^2*f y^2):=(hg.pow 2).add (continuous_const.mul (hf.pow 2))
  have hSquare : 0≤∫ y in (0:ℝ)..2*h,(g y-A y*f y)^2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _=>sq_nonneg _)
  have he : (fun y=>(g y-A y*f y)^2)=fun y=>(g y^2+q^2*f y^2)-(B y*f y^2+2*A y*f y*g y) := by
    funext y
    have H:=congrArg (fun a : ℝ=>a*f y^2) (hAB y)
    nlinarith only [H]
  rw [he,intervalIntegral.integral_sub (hC1.intervalIntegrable _ _) (hDC.intervalIntegrable _ _),HFTC] at hSquare
  have h0 : A 0= -(q*evenRatio (q*h)) := by
    unfold A evenRatio
    rw [zero_sub,mul_neg,Real.sinh_neg,Real.cosh_neg,neg_div,mul_neg]
  have h2 : A (2*h)=q*evenRatio (q*h) := by unfold A;congr 2;ring
  unfold F at hSquare
  rw [h0,h2] at hSquare
  nlinarith only [hSquare]

theorem steklov_transverse_odd_boundary_bound {h : ℝ} (hh : 0<h) (q : ℝ)
    (f g : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g) (hD : ∀ y,HasDerivAt f (g y) y)
    (hOdd : f 0+f (2*h)=0) :
    h⁻¹*(f 0^2+f (2*h)^2) ≤∫ y in (0:ℝ)..2*h,g y^2+q^2*f y^2 := by
  have H:=steklov_interval_FTC_gap (show (0:ℝ)<2*h by positivity) f g hf hg hD
  have hE : f (2*h) = -f 0 := by linarith
  have hI : 0≤∫ y in (0:ℝ)..2*h,q^2*f y^2 :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _=>by positivity)
  rw [intervalIntegral.integral_add ((hg.pow 2).intervalIntegrable _ _) ((continuous_const.mul (hf.pow 2)).intervalIntegrable _ _)]
  have H2 : f 0^2+f (2*h)^2≤h*(∫ y in (0:ℝ)..2*h,g y^2) := by
    rw [hE] at H ⊢
    nlinarith only [H]
  have H3 : h⁻¹*(f 0^2+f (2*h)^2)≤∫ y in (0:ℝ)..2*h,g y^2 := by
    rw [←div_eq_inv_mul,div_le_iff₀ hh]
    simpa only [mul_comm] using H2
  linarith

#print axioms steklov_transverse_ground_bound
#print axioms steklov_transverse_odd_boundary_bound
end SharpSteklov
