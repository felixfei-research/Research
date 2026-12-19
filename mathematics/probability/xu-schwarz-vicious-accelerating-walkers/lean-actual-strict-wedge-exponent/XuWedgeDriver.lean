import XuWedgeControl

open MeasureTheory Set
open scoped Interval
namespace XuLargeN

noncomputable def detourVel (a t : ℝ) : ℝ :=
  Real.exp (-3*t/2)*(32*a*t*(1-t)*(1-2*t))
noncomputable def detourForce (a t : ℝ) : ℝ :=
  Real.exp (-3*t/2)*(32*a*((1-2*t)^2 - 2*t*(1-t)) - 32*a*t*(1-t)*(1-2*t))
noncomputable def detourDriver (a t : ℝ) : ℝ := ∫ s in 0..t, detourForce a s

theorem detour_force_continuous (a : ℝ) : Continuous (detourForce a) := by
  unfold detourForce
  fun_prop

theorem detour_driver_hasDerivAt (a t : ℝ) :
    HasDerivAt (detourDriver a) (detourForce a t) t := by
  have H := detour_force_continuous a
  exact intervalIntegral.integral_hasDerivAt_right (H.intervalIntegrable 0 t)
    H.stronglyMeasurable.aestronglyMeasurable.stronglyMeasurableAtFilter H.continuousAt

theorem detour_position_hasDerivAt (a t : ℝ) :
    HasDerivAt (detourCoordinate a) (detourVel a t - (3/2)*detourCoordinate a t) t := by
  have ht := hasDerivAt_id t
  have hm := (hasDerivAt_const t (1:ℝ)).sub ht
  have hE : HasDerivAt (fun s : ℝ => -3*s/2) (-3/2) t := by
    convert (ht.const_mul (-3)).div_const 2 using 1 <;> norm_num
  unfold detourCoordinate detourVel detourProfile
  convert ((hE.exp.mul (hasDerivAt_const t a)).mul (((ht.mul hm).pow 2).const_mul 16)) using 1 <;> norm_num [Pi.mul_apply, Pi.sub_apply, id] <;> ring

theorem detour_velocity_hasDerivAt (a t : ℝ) :
    HasDerivAt (detourVel a) (detourForce a t - (1/2)*detourVel a t) t := by
  have ht := hasDerivAt_id t
  have hm := (hasDerivAt_const t (1:ℝ)).sub ht
  have hq := (hasDerivAt_const t (1:ℝ)).sub (ht.const_mul 2)
  have hE : HasDerivAt (fun s : ℝ => -3*s/2) (-3/2) t := by
    convert (ht.const_mul (-3)).div_const 2 using 1 <;> norm_num
  unfold detourVel detourForce
  convert (hE.exp.mul (((ht.const_mul (32*a)).mul hm).mul hq)) using 1 <;> norm_num [Pi.mul_apply, Pi.sub_apply, id] <;> ring

theorem generic_driver_convolution (f : ℝ→ℝ) (hf : Continuous f) (t : ℝ) :
    tubeVelocityError 1 (fun r => ∫ s in 0..r, f s) t =
      ∫ s in 0..t, Real.exp (-(1/2)*(t-s))*f s := by
  let u := fun r => ∫ s in 0..r, f s
  let G := fun s => Real.exp (-(1/2)*(t-s))*u s
  have hu (s : ℝ) : HasDerivAt u (f s) s :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 s)
      hf.stronglyMeasurable.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have huc : Continuous u := continuous_iff_continuousAt.mpr fun s => (hu s).continuousAt
  have hlin (s : ℝ) : HasDerivAt (fun s : ℝ => -(1/2)*(t-s)) (1/2) s := by
    convert ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-(1/2)) using 1
    dsimp; ring
  have hg (s : ℝ) : HasDerivAt G
      (Real.exp (-(1/2)*(t-s))*f s+(1/2)*(Real.exp (-(1/2)*(t-s))*u s)) s := by
    convert (hlin s).exp.mul (hu s) using 1
    ring
  have hA : Continuous (fun s : ℝ => Real.exp (-(1/2)*(t-s))*f s) := by fun_prop
  have hB : Continuous (fun s : ℝ => (1/2)*(Real.exp (-(1/2)*(t-s))*u s)) := by fun_prop
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hg s) ((hA.add hB).intervalIntegrable 0 t)
  dsimp [G] at hi
  have h0 : u 0 = 0 := by simp [u]
  rw [intervalIntegral.integral_add (hA.intervalIntegrable 0 t) (hB.intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul, sub_self,mul_zero,Real.exp_zero,one_mul,h0,mul_zero,sub_zero] at hi
  unfold tubeVelocityError
  norm_num only [one_div] at hi ⊢
  change u t - _ = _
  linarith

theorem actual_detour_driven (a t : ℝ) :
    physicalPosition 1 0 0 (detourDriver a) t = detourCoordinate a t := by
  have hc : Continuous (detourCoordinate a) := by unfold detourCoordinate detourProfile; fun_prop
  have hv : Continuous (detourVel a) := by unfold detourVel; fun_prop
  have v0 : detourVel a 0=0 := by simp [detourVel]
  have p0 : detourCoordinate a 0 = 0 := by simp [detourCoordinate,detourProfile]
  have vel (s : ℝ) : physicalVelocity 1 0 (detourDriver a) s = detourVel a s := by
    unfold physicalVelocity detourDriver
    rw [mul_zero,zero_add,generic_driver_convolution _ (detour_force_continuous a)]
    conv_rhs => rw [scalar_variation (1/2) s _ _ (detour_force_continuous a) hv
      (fun r => detour_velocity_hasDerivAt a r), v0, mul_zero,zero_add]
  unfold physicalPosition
  simp_rw [vel]
  conv_rhs => rw [scalar_variation (3/2) t _ _ hv hc (fun r => detour_position_hasDerivAt a r),p0]
  ring_nf

end XuLargeN
