import BaurDiskRadialInverse
import BaurKummerFiniteBranch
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace BaurAnnulus
set_option maxHeartbeats 1600000

theorem baur_integral_trim {f:ℝ→ℝ} (hf:Continuous f) {a b β:ℝ}
    (ha:0≤a) (hab:a≤b) (hb:b≤β)
    (hL:∀ x∈Ioo 0 a,f x=0) (hR:∀ x∈Ioo b β,f x=0) :
    (∫ x in (0:ℝ)..β,f x)=∫ x in a..b,f x := by
  have ha0 : (∫ x in (0:ℝ)..a,f x)=0 := by
    rw [intervalIntegral.integral_of_le ha,integral_Ioc_eq_integral_Ioo]
    have E : (∫ x in Ioo (0:ℝ) a,f x) = ∫ x in Ioo (0:ℝ) a,(0:ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo hL
    simpa using E
  have hb0 : (∫ x in b..β,f x)=0 := by
    rw [intervalIntegral.integral_of_le hb,integral_Ioc_eq_integral_Ioo]
    have E : (∫ x in Ioo b β,f x) = ∫ x in Ioo b β,(0:ℝ) :=
      setIntegral_congr_fun measurableSet_Ioo hR
    simpa using E
  rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 b) (hf.intervalIntegrable b β),
    ←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a b),ha0,hb0,zero_add,add_zero]

theorem baur_zero_deriv_left {v:ℝ→ℝ} {a:ℝ} (h:∀ x≤a,v x=0) {x:ℝ} (hx:x<a):
    deriv v x=0 := by
  have E : v=ᶠ[𝓝 x] (0:ℝ→ℝ) := by filter_upwards [Iio_mem_nhds hx] with y hy;exact h y hy.le
  simpa using E.deriv_eq

theorem baur_zero_deriv_right {v:ℝ→ℝ} {b:ℝ} (h:∀ x≥b,v x=0) {x:ℝ} (hx:b<x):
    deriv v x=0 := by
  have E : v=ᶠ[𝓝 x] (0:ℝ→ℝ) := by filter_upwards [Ioi_mem_nhds hx] with y hy;exact h y hy.le
  simpa using E.deriv_eq

theorem baur_disk_nodal_trim (m:ℕ) {a b β:ℝ} (ha:0≤a) (hab:a≤b) (hb:b≤β)
    {v:ℝ→ℝ} (hv:ContDiff ℝ 2 v) (hL:∀ x≤a,v x=0) (hR:∀ x≥b,v x=0)
    (hNode:v (actualDiskNode m)=0):
    (∫ x in a..b,w m x*(v x)^2)≤∫ x in a..b,p m x*(deriv v x)^2 := by
  have hd:=hv.continuous_deriv (by norm_num)
  have H:=actual_general_disk_nodal_ge m β (ha.trans (hab.trans hb)) v hv hNode (hR β hb)
  unfold actualGeneralDiskN actualGeneralDiskQ at H
  rw [baur_integral_trim ((w_continuous m).mul (hv.continuous.pow 2)) ha hab hb
    (fun x hx=>by simp [hL x hx.2.le]) (fun x hx=>by simp [hR x hx.1.le]),
    baur_integral_trim ((p_continuous m).mul (hd.pow 2)) ha hab hb
    (fun x hx=>by simp [baur_zero_deriv_left hL hx.2]) (fun x hx=>by simp [baur_zero_deriv_right hR hx.1])] at H
  exact H

theorem baur_disk_high_trim (m k:ℕ) (hm:k≤m) {a b β ν:ℝ}
    (ha:0<a) (hab:a≤b) (hb:b<β) (E:ActualPositiveRadialEigen k β ν)
    (hν:ν≤1) (hE:E.v=baurKummer k ν) {v:ℝ→ℝ} (hv:ContDiff ℝ 2 v)
    (hL:v a=0) (hR:v b=0):
    ν*(∫ x in a..b,w m x*(v x)^2)≤∫ x in a..b,p m x*(deriv v x)^2 := by
  have hsub : Icc a b⊆Ioo 0 β := fun x hx=>⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  have hsub' : Icc a b⊆Icc 0 β := fun x hx=>⟨(hsub hx).1.le,(hsub hx).2.le⟩
  have hDD (x:ℝ) (hx:x∈Ioo 0 β):E.ddv x=baurKummerDxx k ν x := by
    have he : E.dv=ᶠ[𝓝 x] baurKummerDx k ν := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      rw [←(E.deriv_v y ⟨hy.1.le,hy.2.le⟩).deriv,hE,(baur_kummer_hasDerivAt k E.nu_pos.le hν y).deriv]
    rw [←(E.deriv_dv x ⟨hx.1.le,hx.2.le⟩).deriv,he.deriv_eq,(baur_kummer_Dx_hasDerivAt k E.nu_pos.le hν x).deriv]
  have hDc : Continuous (baurKummerDxx k ν) := by
    unfold baurKummerDxx
    exact baur_series_continuous (baur_factorial_bound_diff (baur_factorial_bound_diff
      (fun j=>baur_kummer_coeff_abs_bound k j E.nu_pos.le hν)))
  have hDDc : ContinuousOn E.ddv (Icc a b) := hDc.continuousOn.congr fun x hx=>(hDD x (hsub hx))
  exact baur_ground_transform_interval m ν a b ha.le hab E.v E.dv E.ddv v (deriv v)
    (fun x hx=>E.positive x (hsub hx)) (fun x hx=>E.deriv_v x (hsub' hx))
    (fun x hx=>E.deriv_dv x (hsub' hx)) (fun x _=>(hv.differentiable (by norm_num) x).hasDerivAt)
    (E.cont_v.mono hsub') (E.cont_dv.mono hsub') hDDc hv.continuous.continuousOn
    ((hv.continuous_deriv (by norm_num)).continuousOn)
    (fun x hx=>baur_higher_weight_supersolution m k hm E x (hsub hx)) hL hR

theorem baur_disk_weighted_energy_lower (B:ℝ) (hB:0<B) (m:ℕ) {a b ν:ℝ}
    (ha:0<a) (hab:a≤b) {U:ℝ→ℝ} (hU:ContDiff ℝ 2 U)
    (hL:∀ r≤actualRadius B a,U r=0) (hR:∀ r≥actualRadius B b,U r=0)
    (hW:ν*(∫ x in a..b,w m x*(baurRadialInverse B m U x)^2)≤
      ∫ x in a..b,p m x*(deriv (baurRadialInverse B m U) x)^2):
    (B+2*B*ν)*(∫ r in actualRadius B a..actualRadius B b,(U r)^2*r)≤
      ∫ r in actualRadius B a..actualRadius B b,((deriv U r)^2+(actualSlope B m r)^2*(U r)^2)*r := by
  have H:=baur_radial_inverse_interval B hB m hU ha hab hL hR
  rw [H.1,H.2]
  have hC : 0<(2/B)^m/B := by positivity
  have h:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (show 0≤2*B by positivity)) hC.le
  linarith

#print axioms baur_disk_nodal_trim
#print axioms baur_disk_high_trim
#print axioms baur_disk_weighted_energy_lower
end BaurAnnulus
