import BaurFixedDilationDerivative
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace BaurAnnulus
set_option maxHeartbeats 1200000

theorem baur_positive_radial_le_one (m : ℕ) {b ν : ℝ} (hb : 0<b)
    (E : ActualPositiveRadialEigen m b ν) (x : ℝ) (hx : x∈Icc 0 b) : E.v x≤1 := by
  by_cases h : x=0
  · simp [h,E.origin]
  have hx0 : 0<x := lt_of_le_of_ne hx.1 (Ne.symm h)
  obtain ⟨z,hz,hD⟩ := exists_deriv_eq_slope E.v hx0
    (E.cont_v.mono (fun y hy=>⟨hy.1,hy.2.trans hx.2⟩))
    (fun y hy=>(E.deriv_v y ⟨hy.1.le,hy.2.le.trans hx.2⟩).differentiableAt.differentiableWithinAt)
  rw [(E.deriv_v z ⟨hz.1.le,hz.2.le.trans hx.2⟩).deriv,E.origin,sub_zero] at *
  have H := actual_positive_radial_deriv_neg m b ν E z hz.1 (hz.2.le.trans hx.2)
  have hneg : (E.v x-1)/x<0 := by
    simpa [E.origin] using hD.symm ▸ H
  exact (sub_neg.mp (neg_of_div_neg_left hneg hx0.le)).le

def baurRadiusFlux (m : ℕ) (v dv f df : ℝ→ℝ) (x : ℝ) :=
  p m x*(v x*df x-f x*dv x)

theorem baur_radius_flux_derivative (m : ℕ) (ν μ : ℝ) (v dv ddv f df ddf : ℝ→ℝ) (x : ℝ)
    (hv : HasDerivAt v (dv x) x) (hdv : HasDerivAt dv (ddv x) x)
    (hf : HasDerivAt f (df x) x) (hdf : HasDerivAt df (ddf x) x)
    (hV : ActualRadialEigenODE m ν v dv ddv x) (hF : ActualRadialEigenODE m μ f df ddf x) :
    HasDerivAt (baurRadiusFlux m v dv f df) ((ν-μ)*w m x*v x*f x) x := by
  have H := (physical_p_derivative m x).mul ((hv.mul hdf).sub (hf.mul hdv))
  unfold baurRadiusFlux
  convert H using 1
  simp only [Pi.sub_apply,Pi.mul_apply]
  unfold ActualRadialEigenODE at hV hF
  calc
    _=v x*(pprime m x*df x+p m x*ddf x)-f x*(pprime m x*dv x+p m x*ddv x) := by rw [hV,hF];ring
    _=_ := by ring

theorem baur_radius_flux_identity (m : ℕ) {β b ν μ : ℝ} (hβ : 0<β) (hbb : β≤b)
    (E : ActualPositiveRadialEigen m β ν) (F : ActualPositiveRadialEigen m b μ) :
    (ν-μ)*(∫ x in (0:ℝ)..β,w m x*E.v x*F.v x) =
       -(p m β*F.v β*E.dv β) := by
  have hsub : Icc 0 β⊆Icc 0 b := fun x hx=>⟨hx.1,hx.2.trans hbb⟩
  have hI : IntervalIntegrable (fun x=>w m x*E.v x*F.v x) volume 0 β :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hβ.le] using
      (((w_continuous m).continuousOn.mul E.cont_v).mul (F.cont_v.mono hsub)))
  have hD (x : ℝ) (hx : x∈uIcc 0 β) :
      HasDerivAt (baurRadiusFlux m E.v E.dv F.v F.dv)
        ((ν-μ)*(w m x*E.v x*F.v x)) x := by
    have hx' : x∈Icc 0 β := by simpa only [uIcc_of_le hβ.le] using hx
    convert baur_radius_flux_derivative m ν μ E.v E.dv E.ddv F.v F.dv F.ddv x
      (E.deriv_v x hx') (E.deriv_dv x hx') (F.deriv_v x (hsub hx')) (F.deriv_dv x (hsub hx'))
      (E.ode x hx') (F.ode x (hsub hx')) using 1
    ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt hD (hI.const_mul (ν-μ))
  rw [intervalIntegral.integral_const_mul] at H
  have h0 : baurRadiusFlux m E.v E.dv F.v F.dv 0=0 := by simp [baurRadiusFlux,p,pow_succ]
  rw [h0,sub_zero] at H
  unfold baurRadiusFlux at H
  rw [E.outer,zero_mul,zero_sub] at H
  linarith only [H,show p m β * -(F.v β * E.dv β) = -(p m β*F.v β*E.dv β) by ring]

theorem baur_radius_overlap_positive (m : ℕ) {β b ν μ : ℝ} (hβ : 0<β) (hbb : β≤b)
    (E : ActualPositiveRadialEigen m β ν) (F : ActualPositiveRadialEigen m b μ) :
    0<(∫ x in (0:ℝ)..β,w m x*E.v x*F.v x) := by
  have hsub : Icc 0 β⊆Icc 0 b := fun x hx=>⟨hx.1,hx.2.trans hbb⟩
  apply intervalIntegral.integral_pos hβ (((w_continuous m).continuousOn.mul E.cont_v).mul (F.cont_v.mono hsub))
  · intro x hx
    exact mul_nonneg (mul_nonneg (actual_radial_weight_nonneg m x hx.1.le)
      (actual_positive_radial_nonneg m β ν E x ⟨hx.1.le,hx.2⟩))
      (actual_positive_radial_nonneg m b μ F x ⟨hx.1.le,hx.2.trans hbb⟩)
  · refine ⟨β/2,⟨by linarith,by linarith⟩,?_⟩
    exact mul_pos (mul_pos (actual_radial_weight_pos m _ (by linarith))
      (E.positive _ ⟨by linarith,by linarith⟩)) (F.positive _ ⟨by linarith,by linarith⟩)

theorem baur_positive_radius_order (m : ℕ) {β b ν μ : ℝ} (hβ : 0<β) (hbb : β<b)
    (E : ActualPositiveRadialEigen m β ν) (F : ActualPositiveRadialEigen m b μ) : μ<ν := by
  have H := baur_radius_flux_identity m hβ hbb.le E F
  have I := baur_radius_overlap_positive m hβ hbb.le E F
  have hP : 0<p m β := by unfold p; positivity
  have hd := actual_positive_radial_deriv_neg m β ν E β hβ le_rfl
  have hF := F.positive β ⟨hβ,hbb⟩
  have hpos : 0< -(p m β*F.v β*E.dv β) := neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hP hF) hd)
  exact sub_pos.mp (pos_of_mul_pos_left (H.symm ▸ hpos) I.le)

#print axioms baur_positive_radial_le_one
#print axioms baur_radius_flux_identity
#print axioms baur_radius_overlap_positive
#print axioms baur_positive_radius_order
end BaurAnnulus
