import BaurKummerActualEigen
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace BaurAnnulus
set_option maxHeartbeats 1200000

def baurFixedQ (m : ℕ) (β : ℝ) (v' : ℝ→ℝ) := ∫ x in (0:ℝ)..β,p m x*(v' x)^2
def baurFixedN (m : ℕ) (β : ℝ) (v : ℝ→ℝ) := ∫ x in (0:ℝ)..β,w m x*(v x)^2

theorem baur_fixed_radial_energy_eq (m : ℕ) {β ν : ℝ} (hb : 0<β)
    (E : ActualRegularRadialEigen m β ν) :
    baurFixedQ m β E.dv=ν*baurFixedN m β E.v := by
  have H := actual_eigen_cutoff_interval_identity m ν E.v E.dv E.ddv (fun _=>1) (fun _=>0) 0 β
    (fun x hx=>E.deriv_v x (by simpa only [uIcc_of_le hb.le] using hx))
    (fun x hx=>E.deriv_dv x (by simpa only [uIcc_of_le hb.le] using hx))
    (fun _ _=>hasDerivAt_const _ _)
    (fun x hx=>E.ode x (by simpa only [uIcc_of_le hb.le] using hx))
    (by simpa only [uIcc_of_le hb.le] using E.cont_v)
    (by simpa only [uIcc_of_le hb.le] using E.cont_dv)
    continuousOn_const continuousOn_const
  have hP : actualEigenCutoffQ m E.v E.dv (fun _=>1) (fun _=>0) =
      fun x=>p m x*(E.dv x)^2 := by funext x; simp [actualEigenCutoffQ]
  have hN : actualEigenCutoffN m E.v (fun _=>1)=fun x=>w m x*(E.v x)^2 := by
    funext x; simp [actualEigenCutoffN]
  have hC : actualEigenCutoffCost m E.v (fun _=>0)=0 := by funext x; simp [actualEigenCutoffCost]
  rw [hP,hN,hC] at H
  have hB : actualEigenCutoffBoundary m E.v E.dv (fun _=>1) β=0 := by simp [actualEigenCutoffBoundary,E.outer]
  have hZ : actualEigenCutoffBoundary m E.v E.dv (fun _=>1) 0=0 := by simp [actualEigenCutoffBoundary,p,pow_succ]
  rw [hB,hZ] at H
  simp only [Pi.zero_apply,intervalIntegral.integral_zero,add_zero,sub_zero] at H
  unfold baurFixedQ baurFixedN
  linarith

def baurFixedCross (m : ℕ) (β : ℝ) (v dv : ℝ→ℝ) := ∫ x in (0:ℝ)..β,p m x*v x*dv x

theorem baur_fixed_cross_weighted_derivative (m : ℕ) (ν : ℝ) (v dv ddv : ℝ→ℝ)
    (x : ℝ) (hv : HasDerivAt v (dv x) x) (hd : HasDerivAt dv (ddv x) x)
    (hODE : ActualRadialEigenODE m ν v dv ddv x) :
    HasDerivAt (fun t=>t*p m t*v t*dv t)
      (p m x*v x*dv x+x*p m x*(dv x)^2-ν*x*w m x*(v x)^2) x := by
  have D := (((hasDerivAt_id x).mul (physical_p_derivative m x)).mul hv).mul hd
  convert D using 1
  simp only [Pi.mul_apply,id_eq,one_mul]
  unfold ActualRadialEigenODE at hODE
  have H := congrArg (fun z=>x*v x*z) hODE
  linear_combination -H

theorem baur_fixed_radial_weighted_identity (m : ℕ) {β ν : ℝ} (hb : 0<β)
    (E : ActualRegularRadialEigen m β ν) :
    ν*(∫ x in (0:ℝ)..β,x*w m x*(E.v x)^2) =
      (∫ x in (0:ℝ)..β,x*p m x*(E.dv x)^2)+baurFixedCross m β E.v E.dv := by
  have hci : ContinuousOn (fun x=>p m x*E.v x*E.dv x+x*p m x*(E.dv x)^2-ν*x*w m x*(E.v x)^2) (Icc 0 β) :=
    ((((p_continuous m).continuousOn.mul E.cont_v).mul E.cont_dv).add
      (((continuous_id.mul (p_continuous m)).continuousOn).mul (E.cont_dv.pow 2))).sub
      ((((continuous_const.mul continuous_id).mul (w_continuous m)).continuousOn).mul (E.cont_v.pow 2))
  have hi : IntervalIntegrable (fun x=>p m x*E.v x*E.dv x+x*p m x*(E.dv x)^2-ν*x*w m x*(E.v x)^2) volume 0 β :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hb.le] using hci)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx=>baur_fixed_cross_weighted_derivative m ν E.v E.dv E.ddv x
      (E.deriv_v x (by simpa only [uIcc_of_le hb.le] using hx))
      (E.deriv_dv x (by simpa only [uIcc_of_le hb.le] using hx))
      (E.ode x (by simpa only [uIcc_of_le hb.le] using hx))) hi
  have hC : IntervalIntegrable (fun x=>p m x*E.v x*E.dv x) volume 0 β :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hb.le] using ((p_continuous m).continuousOn.mul E.cont_v).mul E.cont_dv)
  have hXQ : IntervalIntegrable (fun x=>x*p m x*(E.dv x)^2) volume 0 β :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hb.le] using (continuous_id.mul (p_continuous m)).continuousOn.mul (E.cont_dv.pow 2))
  have hXN : IntervalIntegrable (fun x=>x*w m x*(E.v x)^2) volume 0 β :=
    ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hb.le] using (continuous_id.mul (w_continuous m)).continuousOn.mul (E.cont_v.pow 2))
  have hEq : (fun x=>p m x*E.v x*E.dv x+x*p m x*(E.dv x)^2-ν*x*w m x*(E.v x)^2)=
    fun x=>p m x*E.v x*E.dv x+x*p m x*(E.dv x)^2-ν*(x*w m x*(E.v x)^2) := by funext x;ring
  rw [hEq,intervalIntegral.integral_sub (hC.add hXQ) (hXN.const_mul _),
    intervalIntegral.integral_add hC hXQ,intervalIntegral.integral_const_mul] at H
  simp only [E.outer,mul_zero,zero_mul,sub_zero] at H
  unfold baurFixedCross
  linarith

theorem baur_fixed_cross_negative (m : ℕ) {β ν : ℝ} (hb : 0<β)
    (E : ActualPositiveRadialEigen m β ν) :
    baurFixedCross m β E.v E.dv<0 := by
  unfold baurFixedCross
  have H : 0<∫ x in (0:ℝ)..β,-(p m x*E.v x*E.dv x) := by
    apply intervalIntegral.integral_pos hb
    · exact (((p_continuous m).continuousOn.mul E.cont_v).mul E.cont_dv).neg
    · intro x hx
      have hp : 0<p m x := by have hx0 := hx.1; unfold p; positivity
      have hv : 0≤E.v x := actual_positive_radial_nonneg m β ν E x ⟨hx.1.le,hx.2⟩
      have hd := actual_positive_radial_deriv_neg m β ν E x hx.1 hx.2
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le hv) hd.le)
    · refine ⟨β/2,⟨by linarith,by linarith⟩,?_⟩
      have hx : (β/2)∈Ioo 0 β := ⟨by linarith,by linarith⟩
      have hp : 0<p m (β/2) := by unfold p; positivity
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos hp (E.positive _ hx))
        (actual_positive_radial_deriv_neg m β ν E _ hx.1 hx.2.le))
  rw [intervalIntegral.integral_neg] at H
  linarith

#print axioms baur_fixed_radial_energy_eq
#print axioms baur_fixed_cross_weighted_derivative
#print axioms baur_fixed_radial_weighted_identity
#print axioms baur_fixed_cross_negative
end BaurAnnulus
