import BaurDiskSectorLower
import BaurDiskFourierDecomposition
noncomputable section
open Real Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace BaurAnnulus
set_option maxHeartbeats 1800000

def baurRealSectorMass (l u:ℝ) (U:ℝ→ℝ) := ∫ r in l..u,U r^2*r
def baurRealSectorEnergy (B:ℝ) (m:ℤ) (l u:ℝ) (U:ℝ→ℝ) :=
  ∫ r in l..u,((deriv U r)^2+(baurSignedSlope B m r)^2*(U r)^2)*r

theorem baur_negative_sector_shift (B:ℝ) (m:ℕ) (l u:ℝ) (hl:0<l) (hlu:l≤u)
    {U:ℝ→ℝ} (hU:ContDiff ℝ 2 U):
    baurRealSectorEnergy B (-(m:ℤ)) l u U =
      baurRealSectorEnergy B (m:ℤ) l u U+2*B*(m:ℝ)*baurRealSectorMass l u U := by
  have hDc:=hU.continuous_deriv (by norm_num)
  have hN:IntervalIntegrable (fun r=>U r^2*r) volume l u :=
    (hU.continuous.pow 2 |>.mul continuous_id).intervalIntegrable _ _
  have hP:ContinuousOn (fun r=>((m:ℝ)/r-B*r/2)) (Icc l u) :=
    (continuousOn_const.div continuousOn_id (fun r hr=>(hl.trans_le hr.1).ne')).sub
      ((continuousOn_const.mul continuousOn_id).div_const 2)
  have hE:IntervalIntegrable (fun r=>((deriv U r)^2+(baurSignedSlope B (m:ℤ) r)^2*(U r)^2)*r) volume l u := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hlu]
    exact (((hDc.continuousOn.pow 2).add ((hP.pow 2).mul (hU.continuous.continuousOn.pow 2))).mul continuousOn_id)
  unfold baurRealSectorEnergy baurRealSectorMass
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hE (hN.const_mul _)]
  apply intervalIntegral.integral_congr
  intro r hr
  dsimp only
  rw [uIcc_of_le hlu] at hr
  have hr0:0<r:=hl.trans_le hr.1
  unfold baurSignedSlope
  push_cast
  field_simp [hr0.ne']
  ring

theorem baur_real_disk_sector_lower (B:ℝ) (hB:0<B) (k:ℕ) {β ν:ℝ}
    (E:ActualPositiveRadialEigen k β ν) (hν:ν≤1) (hE:E.v=baurKummer k ν)
    {a b:ℝ} (ha:0<a) (hab:a≤b) (hb:b<β) (m:ℤ) {U:ℝ→ℝ} (hU:ContDiff ℝ 2 U)
    (hL:∀ r≤actualRadius B a,U r=0) (hR:∀ r≥actualRadius B b,U r=0)
    (hNode:0≤m→m.toNat<k→U (actualRadius B (actualDiskNode m.toNat))=0):
    (B+2*B*ν)*baurRealSectorMass (actualRadius B a) (actualRadius B b) U≤
      baurRealSectorEnergy B m (actualRadius B a) (actualRadius B b) U := by
  have hN:0≤baurRealSectorMass (actualRadius B a) (actualRadius B b) U := by
    unfold baurRealSectorMass
    apply intervalIntegral.integral_nonneg (actual_radius_monotone B hB hab)
    intro r hr
    have hr0:0<r := (actual_radius_positive B a hB ha).trans_le hr.1
    positivity
  by_cases hm:0≤m
  · let j:=m.toNat
    have hmj:(j:ℤ)=m := Int.toNat_of_nonneg hm
    rw [←hmj]
    unfold baurRealSectorEnergy baurRealSectorMass
    have hEq : baurSignedSlope B (j:ℤ)=actualSlope B j := by funext r;simp [baurSignedSlope,actualSlope]
    rw [hEq]
    let v:=baurRadialInverse B j U
    have hv:=baur_radial_inverse_smooth B hB j hU ha hL
    have hVL:∀ x≤a,v x=0 := fun x hx=>baur_radial_inverse_zero_left B hB j ha hL hx
    have hVR:∀ x≥b,v x=0 := fun x hx=>baur_radial_inverse_zero_right B hB j (ha.trans_le hab) hR hx
    have W:ν*(∫ x in a..b,w j x*(v x)^2)≤∫ x in a..b,p j x*(deriv v x)^2 := by
      by_cases hk:j<k
      · have hN0:0≤∫ x in a..b,w j x*(v x)^2 := by
          apply intervalIntegral.integral_nonneg hab
          intro x hx
          exact mul_nonneg (actual_radial_weight_nonneg j x (ha.le.trans hx.1)) (sq_nonneg _)
        have hVnode:v (actualDiskNode j)=0 := by
          unfold v baurRadialInverse
          rw [if_pos (actual_disk_node_pos j),hNode hm hk,zero_div]
        have hQ:=baur_disk_nodal_trim j ha.le hab hb.le hv hVL hVR hVnode
        exact (mul_le_of_le_one_left hN0 hν).trans hQ
      · exact baur_disk_high_trim j k (le_of_not_gt hk) ha hab hb E hν hE hv (hVL a le_rfl) (hVR b le_rfl)
    exact baur_disk_weighted_energy_lower B hB j ha hab hU hL hR W
  · have hneg:m<0:=lt_of_not_ge hm
    let j:=m.natAbs
    have hJ:1≤j := by
      dsimp [j]
      have h0:m.natAbs≠0 := by simp [ne_of_lt hneg]
      omega
    have hmj:m=-(j:ℤ) := by
      dsimp [j]
      omega
    rw [hmj,baur_negative_sector_shift B j _ _ (actual_radius_positive B a hB ha)
      (actual_radius_monotone B hB hab) hU]
    have hK : B*baurRealSectorMass (actualRadius B a) (actualRadius B b) U≤
        baurRealSectorEnergy B (j:ℤ) (actualRadius B a) (actualRadius B b) U := by
      unfold baurRealSectorMass baurRealSectorEnergy
      have hEq : baurSignedSlope B (j:ℤ)=actualSlope B j := by funext r;simp [baurSignedSlope,actualSlope]
      rw [hEq]
      have W : (0:ℝ)*(∫ x in a..b,w j x*(baurRadialInverse B j U x)^2)≤
          ∫ x in a..b,p j x*(deriv (baurRadialInverse B j U) x)^2 := by
        rw [zero_mul]
        apply intervalIntegral.integral_nonneg hab
        intro x hx
        have hx0:0<x:=ha.trans_le hx.1
        unfold p
        positivity
      simpa using baur_disk_weighted_energy_lower B hB j ha hab hU hL hR W
    have hjr : (1:ℝ)≤j := by exact_mod_cast hJ
    have hJν : ν≤(j:ℝ) := hν.trans hjr
    have hMul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hJν (show 0≤2*B by positivity)) hN
    linarith

#print axioms baur_negative_sector_shift
#print axioms baur_real_disk_sector_lower
end BaurAnnulus
