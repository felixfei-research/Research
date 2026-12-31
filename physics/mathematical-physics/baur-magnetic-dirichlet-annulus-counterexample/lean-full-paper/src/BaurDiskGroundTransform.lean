import BaurKummerRadiusComparison
import BaurDiskGeneralNodalComparator
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace BaurAnnulus
set_option maxHeartbeats 1600000

theorem baur_weight_pprime (m : ℕ) (x : ℝ) : pprime m x=w m x*((m:ℝ)+1-x) := by
  unfold pprime
  rw [actual_p_eq_xw]
  ring

theorem baur_higher_weight_supersolution (m k : ℕ) (hm : k≤m) {β ν : ℝ}
    (E : ActualPositiveRadialEigen k β ν) (x : ℝ) (hx : x∈Ioo 0 β) :
    pprime m x*E.dv x+p m x*E.ddv x+ν*w m x*E.v x≤0 := by
  have hk:=E.ode x ⟨hx.1.le,hx.2.le⟩
  unfold ActualRadialEigenODE at hk
  rw [baur_weight_pprime,actual_p_eq_xw] at hk
  have hw : 0<w k x := actual_radial_weight_pos k x hx.1
  have h0 : x*E.ddv x+((k:ℝ)+1-x)*E.dv x+ν*E.v x=0 := by
    have H : w k x*(x*E.ddv x+((k:ℝ)+1-x)*E.dv x+ν*E.v x)=0 := by linarith only [hk]
    exact (mul_eq_zero.mp H).resolve_left hw.ne'
  have hkm : 0≤(m:ℝ)-(k:ℝ) := sub_nonneg.mpr (by exact_mod_cast hm)
  have hd := actual_positive_radial_deriv_neg k β ν E x hx.1 hx.2.le
  rw [baur_weight_pprime,actual_p_eq_xw]
  have he : w m x*((m:ℝ)-(k:ℝ))*E.dv x≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (actual_radial_weight_nonneg m x hx.1.le) hkm) hd.le
  calc
    _=w m x*(x*E.ddv x+((k:ℝ)+1-x)*E.dv x+ν*E.v x)+
        w m x*((m:ℝ)-(k:ℝ))*E.dv x := by ring
    _≤0 := by rw [h0,mul_zero,zero_add]; exact he

def baurGroundBoundary (m : ℕ) (g dg f : ℝ→ℝ) (x : ℝ) :=
  p m x*dg x/g x*(f x)^2

theorem baur_ground_boundary_derivative (m : ℕ) (ν : ℝ)
    (g dg ddg f df : ℝ→ℝ) (x : ℝ) (hg : g x≠0)
    (hG : HasDerivAt g (dg x) x) (hDG : HasDerivAt dg (ddg x) x)
    (hF : HasDerivAt f (df x) x) :
    HasDerivAt (baurGroundBoundary m g dg f)
      (p m x*(df x)^2-ν*w m x*(f x)^2-
        p m x*(df x-dg x/g x*f x)^2+
        (pprime m x*dg x+p m x*ddg x+ν*w m x*g x)/g x*(f x)^2) x := by
  have H:=(((physical_p_derivative m x).mul hDG).div hG hg).mul (hF.pow 2)
  unfold baurGroundBoundary
  convert H using 1
  simp only [Pi.mul_apply,Pi.div_apply,Pi.pow_apply,Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one]
  field_simp [hg]
  ring

theorem baur_ground_transform_interval (m : ℕ) (ν a b : ℝ) (ha : 0≤a) (hab : a≤b)
    (g dg ddg f df : ℝ→ℝ)
    (hg : ∀ x∈Icc a b,0<g x) (hG : ∀ x∈Icc a b,HasDerivAt g (dg x) x)
    (hDG : ∀ x∈Icc a b,HasDerivAt dg (ddg x) x)
    (hF : ∀ x∈Icc a b,HasDerivAt f (df x) x)
    (hGc : ContinuousOn g (Icc a b)) (hDGc : ContinuousOn dg (Icc a b))
    (hDDGc : ContinuousOn ddg (Icc a b))
    (hFc : ContinuousOn f (Icc a b)) (hDFc : ContinuousOn df (Icc a b))
    (hSup : ∀ x∈Icc a b,pprime m x*dg x+p m x*ddg x+ν*w m x*g x≤0)
    (hfa : f a=0) (hfb : f b=0) :
    ν*(∫ x in a..b,w m x*(f x)^2)≤∫ x in a..b,p m x*(df x)^2 := by
  let Q := fun x=>p m x*(df x)^2
  let N := fun x=>w m x*(f x)^2
  let S := fun x=>p m x*(df x-dg x/g x*f x)^2
  let T := fun x=>(pprime m x*dg x+p m x*ddg x+ν*w m x*g x)/g x*(f x)^2
  have hQ : IntervalIntegrable Q volume a b := ContinuousOn.intervalIntegrable
    (by simpa only [uIcc_of_le hab] using (p_continuous m).continuousOn.mul (hDFc.pow 2))
  have hN : IntervalIntegrable N volume a b := ContinuousOn.intervalIntegrable
    (by simpa only [uIcc_of_le hab] using (w_continuous m).continuousOn.mul (hFc.pow 2))
  have hGc0 : ∀ x∈Icc a b,g x≠0 := fun x hx=>(hg x hx).ne'
  have hSc : ContinuousOn S (Icc a b) := (p_continuous m).continuousOn.mul ((hDFc.sub ((hDGc.div hGc hGc0).mul hFc)).pow 2)
  have hS : IntervalIntegrable S volume a b := ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hab] using hSc)
  have hP : Continuous (pprime m) := by
    rw [show pprime m=(fun x=>w m x*((m:ℝ)+1-x)) from funext (baur_weight_pprime m)]
    exact (w_continuous m).mul (continuous_const.sub continuous_id)
  have hTc : ContinuousOn T (Icc a b) :=
    ((((hP.continuousOn.mul hDGc).add ((p_continuous m).continuousOn.mul hDDGc)).add
      ((continuousOn_const.mul (w_continuous m).continuousOn).mul hGc)).div hGc hGc0).mul (hFc.pow 2)
  have hT : IntervalIntegrable T volume a b := ContinuousOn.intervalIntegrable (by simpa only [uIcc_of_le hab] using hTc)
  have H : ∀ x∈uIcc a b,HasDerivAt (baurGroundBoundary m g dg f) (Q x-ν*N x-S x+T x) x := by
    intro x hx
    have hx' : x∈Icc a b := by simpa only [uIcc_of_le hab] using hx
    convert baur_ground_boundary_derivative m ν g dg ddg f df x (hGc0 x hx')
      (hG x hx') (hDG x hx') (hF x hx') using 1
    dsimp [Q,N,S,T];ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt H (((hQ.sub (hN.const_mul ν)).sub hS).add hT)
  rw [intervalIntegral.integral_add ((hQ.sub (hN.const_mul ν)).sub hS) hT,
    intervalIntegral.integral_sub (hQ.sub (hN.const_mul ν)) hS,
    intervalIntegral.integral_sub hQ (hN.const_mul ν),intervalIntegral.integral_const_mul] at hFTC
  have hS0 : 0≤∫ x in a..b,S x := by
    apply intervalIntegral.integral_nonneg hab
    intro x hx
    have hx0 : 0≤x := ha.trans hx.1
    exact mul_nonneg (by unfold p; positivity : 0≤p m x) (sq_nonneg _)
  have hT0 : (∫ x in a..b,T x)≤0 := by
    apply neg_nonneg.mp
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_nonneg hab
    intro x hx
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (hSup x hx) (hg x hx).le) (sq_nonneg _))
  have ha0 : baurGroundBoundary m g dg f a=0 := by simp [baurGroundBoundary,hfa]
  have hb0 : baurGroundBoundary m g dg f b=0 := by simp [baurGroundBoundary,hfb]
  rw [ha0,hb0,sub_self] at hFTC
  linarith

#print axioms baur_higher_weight_supersolution
#print axioms baur_ground_boundary_derivative
#print axioms baur_ground_transform_interval
end BaurAnnulus
