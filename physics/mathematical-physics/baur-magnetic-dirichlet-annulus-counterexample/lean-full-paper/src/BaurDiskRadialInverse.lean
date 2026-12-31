import BaurDiskGroundTransform
import BaurActualRadialIntervals
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace BaurAnnulus
set_option maxHeartbeats 1600000

def baurRadialInverse (B:ℝ) (m:ℕ) (U:ℝ→ℝ) (x:ℝ) :=
  if 0<x then U (actualRadius B x)/actualG B m (actualRadius B x) else 0

theorem baur_actual_G_pos (B:ℝ) (m:ℕ) {r:ℝ} (hr:0<r):0<actualG B m r := by
  unfold actualG;positivity

theorem baur_radius_X (B:ℝ) (hB:0<B) {r:ℝ} (hr:0≤r):actualRadius B (actualX B r)=r := by
  unfold actualRadius actualX
  have H : 2*(B*r^2/2)/B=r^2 := by field_simp
  rw [H,Real.sqrt_sq hr]

theorem baur_radial_inverse_trial (B:ℝ) (hB:0<B) (m:ℕ) (U:ℝ→ℝ) {r:ℝ} (hr:0<r):
    actualRadialTrial B m (baurRadialInverse B m U) r=U r := by
  unfold actualRadialTrial baurRadialInverse
  rw [if_pos (show 0<actualX B r by unfold actualX;positivity),baur_radius_X B hB hr.le]
  field_simp [(baur_actual_G_pos B m hr).ne']

theorem baur_radius_contDiffAt (B:ℝ) (hB:0<B) {x:ℝ} (hx:0<x):
    ContDiffAt ℝ 2 (actualRadius B) x := by
  unfold actualRadius
  have h:ContDiffAt ℝ 2 (fun x:ℝ=>2*x/B) x := by fun_prop
  exact h.sqrt (by positivity)

theorem baur_radial_inverse_pos_smooth (B:ℝ) (hB:0<B) (m:ℕ) {U:ℝ→ℝ}
    (hU:ContDiff ℝ 2 U) {x:ℝ} (hx:0<x):
    ContDiffAt ℝ 2 (baurRadialInverse B m U) x := by
  have hR:=baur_radius_contDiffAt B hB hx
  have hG:ContDiff ℝ 2 (actualG B m) := by unfold actualG;fun_prop
  have h:= (hU.contDiffAt.comp x hR).div (hG.contDiffAt.comp x hR)
    (baur_actual_G_pos B m (actual_radius_positive B x hB hx)).ne'
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy
  simp [baurRadialInverse,show 0<y from hy]

theorem baur_radial_inverse_zero_left (B:ℝ) (hB:0<B) (m:ℕ) {U:ℝ→ℝ}
    {a:ℝ} (ha:0<a) (hU:∀ r≤actualRadius B a,U r=0) {x:ℝ} (hx:x≤a):
    baurRadialInverse B m U x=0 := by
  unfold baurRadialInverse
  split_ifs with h
  · rw [hU _ (actual_radius_monotone B hB hx),zero_div]
  · rfl

theorem baur_radial_inverse_zero_right (B:ℝ) (hB:0<B) (m:ℕ) {U:ℝ→ℝ}
    {b:ℝ} (hb:0<b) (hU:∀ r≥actualRadius B b,U r=0) {x:ℝ} (hx:b≤x):
    baurRadialInverse B m U x=0 := by
  rw [baurRadialInverse,if_pos (hb.trans_le hx),hU _ (actual_radius_monotone B hB hx),zero_div]

theorem baur_radial_inverse_smooth (B:ℝ) (hB:0<B) (m:ℕ) {U:ℝ→ℝ} (hU:ContDiff ℝ 2 U)
    {a:ℝ} (ha:0<a) (hZero:∀ r≤actualRadius B a,U r=0):
    ContDiff ℝ 2 (baurRadialInverse B m U) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx:0<x
  · exact baur_radial_inverse_pos_smooth B hB m hU hx
  · have hx' : x<a := lt_of_le_of_lt (le_of_not_gt hx) ha
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx'] with y hy
    exact baur_radial_inverse_zero_left B hB m ha hZero hy.le

theorem baur_radial_inverse_deriv_trial (B:ℝ) (hB:0<B) (m:ℕ) {U:ℝ→ℝ}
    (hU:ContDiff ℝ 2 U) {a:ℝ} (ha:0<a) (hZero:∀ r≤actualRadius B a,U r=0)
    {r:ℝ} (hr:0<r):
    actualRadialTrialDerivative B m (baurRadialInverse B m U) (deriv (baurRadialInverse B m U)) r=deriv U r := by
  let v:=baurRadialInverse B m U
  have hv:=baur_radial_inverse_smooth B hB m hU ha hZero
  have H := actual_radial_trial_derivative B m v (deriv v) r hr ((hv.differentiable (by norm_num) _).hasDerivAt)
  have E : actualRadialTrial B m v=ᶠ[𝓝 r] U := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact baur_radial_inverse_trial B hB m U hs
  exact H.deriv.symm.trans E.deriv_eq

theorem baur_radial_inverse_interval (B:ℝ) (hB:0<B) (m:ℕ) {U:ℝ→ℝ}
    (hU:ContDiff ℝ 2 U) {a b:ℝ} (ha:0<a) (hab:a≤b)
    (hLeft:∀ r≤actualRadius B a,U r=0) (hRight:∀ r≥actualRadius B b,U r=0):
    let v:=baurRadialInverse B m U
    let N:=∫ x in a..b,w m x*(v x)^2
    let Q:=∫ x in a..b,p m x*(deriv v x)^2
    (∫ r in actualRadius B a..actualRadius B b,(U r)^2*r)=((2/B)^m/B)*N ∧
    (∫ r in actualRadius B a..actualRadius B b,((deriv U r)^2+(actualSlope B m r)^2*(U r)^2)*r)=
      ((2/B)^m/B)*(B*N+2*B*Q) := by
  let v:=baurRadialInverse B m U
  have hv:=baur_radial_inverse_smooth B hB m hU ha hLeft
  have hd:=hv.continuous_deriv (by norm_num)
  have H:=actual_radial_interval_norm_energy B m hB v (deriv v) a b ha hab
    (fun x _=>(hv.differentiable (by norm_num) x).hasDerivAt) hv.continuous.continuousOn hd.continuousOn
  have hVa:v a=0 := baur_radial_inverse_zero_left B hB m ha hLeft le_rfl
  have hVb:v b=0 := baur_radial_inverse_zero_right B hB m (ha.trans_le hab) hRight le_rfl
  have hBa:actualGroundBoundary m v a=0 := by simp [actualGroundBoundary,hVa]
  have hBb:actualGroundBoundary m v b=0 := by simp [actualGroundBoundary,hVb]
  rw [hBa,hBb,sub_self,mul_zero,add_zero] at H
  have hl:0<actualRadius B a:=actual_radius_positive B a hB ha
  have hlu:=actual_radius_monotone B hB hab
  refine ⟨?_,?_⟩
  · rw [←H.1]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hlu] at hr
    dsimp only [v]
    rw [baur_radial_inverse_trial B hB m U (hl.trans_le hr.1)]
  · rw [←H.2]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hlu] at hr
    unfold actualRadialEnergy
    dsimp only [v]
    rw [baur_radial_inverse_trial B hB m U (hl.trans_le hr.1),
      baur_radial_inverse_deriv_trial B hB m hU ha hLeft (hl.trans_le hr.1)]

#print axioms baur_radial_inverse_smooth
#print axioms baur_radial_inverse_trial
#print axioms baur_radial_inverse_interval
end BaurAnnulus
