import RobinCapsuleSignedNormal
import RobinCapsuleAxialSlices
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
set_option maxHeartbeats 2000000
theorem cap_signed_normal_slice (D ε x:ℝ) (hε:0<ε) (hD:ε<D/2) (hx:|x|≤D/2):
    capSignedNormal D ε x=if x< -(D/2-ε) then (x+(D/2-ε))/ε else if (D/2-ε)<x then (x-(D/2-ε))/ε else 0 := by
  rw [cap_signed_normal_eq D ε x hε hD.le hx]
  unfold capsuleClamp
  split_ifs with h1 h2
  · rw [min_eq_left (by linarith),max_eq_left h1.le];ring
  · rw [min_eq_right h2.le,max_eq_right (by linarith)]
  · rw [min_eq_left (le_of_not_gt h2),max_eq_right (le_of_not_gt h1),sub_self,zero_div]
theorem cap_signed_slice_FTC {D ε h:ℝ} (hε:0<ε) (hD:ε<D/2) (hh:0<h) (hh':h≤ε)
    {f:ℝ→ℝ} (hf:ContDiff ℝ 1 f)
    (hI:IntegrableOn (deriv (fun x=>capSignedNormal D ε x*f x)) (Icc (-(D/2-ε+h)) (D/2-ε+h)) volume):
    (∫ x in Ioo (-(D/2-ε+h)) (D/2-ε+h),deriv (fun x=>capSignedNormal D ε x*f x) x)=
      h/ε*(f (D/2-ε+h)+f (-(D/2-ε+h))) := by
  let a:=D/2-ε
  let G (x:ℝ):=capSignedNormal D ε x*f x
  have ha:0<a:=by dsimp [a];linarith
  obtain ⟨C,hC⟩:=cap_signed_normal_lip D ε
  have hG:Continuous G:=hC.continuous.mul hf.continuous
  change IntegrableOn (deriv G) (Icc (-(a+h)) (a+h)) volume at hI
  have hI1:IntervalIntegrable (deriv G) volume (-(a+h)) (-a):=by
    apply intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)|>.2
    exact hI.mono_set (fun x hx=>⟨hx.1,by linarith [hx.2]⟩)
  have hI2:IntervalIntegrable (deriv G) volume (-a) a:=by
    apply intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)|>.2
    exact hI.mono_set (fun x hx=>⟨by linarith [hx.1],by linarith [hx.2]⟩)
  have hI3:IntervalIntegrable (deriv G) volume a (a+h):=by
    apply intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)|>.2
    exact hI.mono_set (fun x hx=>⟨by linarith [hx.1],hx.2⟩)
  have HE (x:ℝ) (hx:x∈Icc (-(a+h)) (a+h)):G x=(if x< -a then (x+a)/ε else if a<x then (x-a)/ε else 0)*f x:=by
    unfold G
    rw [cap_signed_normal_slice D ε x hε hD]
    exact abs_le.mpr ⟨by dsimp [a] at hx;linarith [hx.1],by dsimp [a] at hx;linarith [hx.2]⟩
  have h1:(∫ x in -(a+h)..(-a),deriv G x)=G (-a)-G (-(a+h)):=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hG.continuousOn _ hI1
    intro x hx
    let U (x:ℝ):=(x+a)/ε*f x
    have hU:ContDiff ℝ 1 U:=by unfold U;fun_prop
    have H:G=ᶠ[𝓝 x] U:=by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [HE y ⟨hy.1.le,by linarith [hy.2]⟩,if_pos hy.2]
    rw [H.deriv_eq]
    exact (hU.differentiable (by simp) x).hasDerivAt.congr_of_eventuallyEq H
  have h2:(∫ x in -a..a,deriv G x)=G a-G (-a):=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hG.continuousOn _ hI2
    intro x hx
    have H:G=ᶠ[𝓝 x] (fun _=>0):=by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [HE y ⟨by linarith [hy.1],by linarith [hy.2]⟩,if_neg (not_lt_of_ge hy.1.le),if_neg (not_lt_of_ge hy.2.le),zero_mul]
    rw [H.deriv_eq]
    simpa using (((hasDerivAt_const x (0:ℝ))).congr_of_eventuallyEq H)
  have h3:(∫ x in a..(a+h),deriv G x)=G (a+h)-G a:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hG.continuousOn _ hI3
    intro x hx
    let U (x:ℝ):=(x-a)/ε*f x
    have hU:ContDiff ℝ 1 U:=by unfold U;fun_prop
    have H:G=ᶠ[𝓝 x] U:=by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [HE y ⟨by linarith [hy.1],hy.2.le⟩,if_neg (by linarith [hy.1]),if_pos hy.1]
    rw [H.deriv_eq]
    exact (hU.differentiable (by simp) x).hasDerivAt.congr_of_eventuallyEq H
  have H:=intervalIntegral.integral_add_adjacent_intervals (hI1.trans hI2) hI3
  rw [←intervalIntegral.integral_add_adjacent_intervals hI1 hI2,h1,h2,h3] at H
  have hR:G (a+h)=h/ε*f (a+h):=by rw [HE (a+h) ⟨by linarith,le_rfl⟩,if_neg (by linarith),if_pos (by linarith)];ring
  have hL:G (-(a+h))= -h/ε*f (-(a+h)):=by rw [HE (-(a+h)) ⟨le_rfl,by linarith⟩,if_pos (by linarith)];ring
  rw [hR,hL] at H
  change (∫ x in Ioo (-(a+h)) (a+h),deriv G x)=_
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by linarith : -(a+h)≤a+h),←H]
  ring
#print axioms cap_signed_normal_slice
#print axioms cap_signed_slice_FTC
end RobinFull
