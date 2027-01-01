import RobinPhysicalModeWeakEquation
import RobinLocalizedLiftEnergy
import RobinAnisotropicCross
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1800000
theorem scaled_mode_weak_equation (K:DiameterAlignedBody) {β E l t:ℝ} (hβ:0<β)
    (hW:∀ x∈Icc l t,1/2≤physicalCoreWidth K x)
    {g:ℝ→ℝ} (hSupp:∀ x∉Icc l t,g x=0) (hCont:Continuous (localPhysicalTrial K β l t g))
    {C:ℝ} (hC:0≤C) (hG:∀ x,|g x|≤C)
    (u v:H1 (alignedRobinRegion K)) (hu:WeakRobinEigen (alignedRobinCentered K) β E u)
    (hm:(H1Mass (alignedRobinRegion K) v:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier] localPhysicalTrial K β l t g)
    (ht:(H1Trace (alignedRobinCentered K) v:Point 2→ℝ)=ᵐ[alignedSurface K] localPhysicalTrial K β l t g)
    (hp:∀ i:Fin 2,(partialMap (alignedRobinRegion K).carrier i v.val:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier]
      fun z=>lineDeriv ℝ (localPhysicalTrial K β l t g) z (EuclideanSpace.single i 1)) :
    let D:=localizedRegion K β hβ
    let U:=localizedLift K β hβ u
    let V:=localizedLift K β hβ v
    let r:=alignedLocalizationRadius K β
    ⟪partialMap D.carrier 0 V.val,partialMap D.carrier 0 U.val⟫_ℝ+
      (∫ z,r^2*(alignedFiberGround K β (localizedAxial K β hβ (euclideanX z))-E)*H1Mass D V z*H1Mass D U z ∂BulkMeasure D.carrier)+
      r^2*β*(∫ z,(1-|alignedNy K z|)*localPhysicalTrial K β l t g z*H1Trace (alignedRobinCentered K) u z ∂alignedSurface K)=0 := by
  dsimp only
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let c:=localizedCenter K β hβ
  let J:=alignedRobinRegion K
  let D:=localizedRegion K β hβ
  let U:=localizedLift K β hβ u
  let V:=localizedLift K β hβ v
  let hr:=aligned_localization_radius_pos K hβ
  let he:0<e:=(aligned_thickness_spec K).2.1
  let F:=localPhysicalTrial K β l t g
  let q (z:Point 2):=r^2*(alignedFiberGround K β (euclideanX z)-E)
  have hq:Measurable q:=measurable_const.mul (((aligned_fiber_ground_measurable K β).comp euclideanX_lipschitz.continuous.measurable).sub measurable_const)
  have H:=physical_mode_weak_equation K hβ hW hSupp hCont hC hG u v hu hm ht hp
  have hP:⟪partialMap J.carrier 0 v.val,partialMap J.carrier 0 u.val⟫_ℝ=
    ∫ z,lineDeriv ℝ F z (EuclideanSpace.single (0:Fin 2) 1)*partialMap J.carrier 0 u.val z ∂BulkMeasure J.carrier:=by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hp 0] with z hz
    rw [show partialMap J.carrier 0 v.val z=lineDeriv ℝ F z (EuclideanSpace.single 0 1) from hz]
    simp [RCLike.inner_apply,mul_comm]
  have H1:=anisotropic_normalized_partial_inner J c r e hr he v u 0
  change ⟪partialMap D.carrier 0 V.val,partialMap D.carrier 0 U.val⟫_ℝ=r^2*⟪partialMap J.carrier 0 v.val,partialMap J.carrier 0 u.val⟫_ℝ at H1
  have H2:=anisotropic_normalized_weight_cross J c r e hr he v u hq
  change (∫ z,q (anisotropicPull c r e z)*H1Mass D V z*H1Mass D U z ∂BulkMeasure D.carrier)=_ at H2
  have hEq (z:Point 2):q (anisotropicPull c r e z)=r^2*(alignedFiberGround K β (localizedAxial K β hβ (euclideanX z))-E):=by
    simp [q,anisotropicPull,localizedAxial,c,r,planeCart_x]
  simp_rw [hEq] at H2
  have hMass:(∫ z,q z*H1Mass J v z*H1Mass J u z ∂BulkMeasure J.carrier)=
      r^2*(∫ z,(alignedFiberGround K β (euclideanX z)-E)*F z*H1Mass J u z ∂BulkMeasure J.carrier):=by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hm] with z hz
    rw [show H1Mass J v z=F z from hz]
    unfold q;ring
  rw [hMass] at H2
  change ⟪partialMap D.carrier 0 V.val,partialMap D.carrier 0 U.val⟫_ℝ+
    (∫ z,r^2*(alignedFiberGround K β (localizedAxial K β hβ (euclideanX z))-E)*H1Mass D V z*H1Mass D U z ∂BulkMeasure D.carrier)+_ =_
  rw [H1,hP,H2]
  linear_combination r^2*H
#print axioms scaled_mode_weak_equation
end RobinFull
