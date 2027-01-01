import RobinLocalizedLiftEnergy
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1200000
theorem localized_lift_weight_integral (K : DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    (u:H1 (alignedRobinRegion K)) {q:ℝ→ℝ} (hq:Measurable q) :
    (∫ z,q (localizedAxial K β hβ (euclideanX z))*(H1Mass (localizedRegion K β hβ) (localizedLift K β hβ u) z)^2
      ∂BulkMeasure (localizedRegion K β hβ).carrier)=
      ∫ z,q (euclideanX z)*(H1Mass (alignedRobinRegion K) u z)^2 ∂BulkMeasure (alignedRobinRegion K).carrier := by
  let J:=alignedRobinRegion K
  let D:=localizedRegion K β hβ
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let c:=localizedCenter K β hβ
  have hr:=aligned_localization_radius_pos K hβ
  have he:0<e:=(aligned_thickness_spec K).2.1
  have hAE:=anisotropic_normalized_mass_ae J c r e hr he u
  let F (z:Point 2):=q (euclideanX z)*(H1Mass J u z)^2
  have hF:Measurable F:=(hq.comp euclideanX_lipschitz.continuous.measurable).mul ((Lp.stronglyMeasurable (H1Mass J u)).measurable.pow_const 2)
  have hEq : (∫ z,q (localizedAxial K β hβ (euclideanX z))*(H1Mass D (localizedLift K β hβ u) z)^2 ∂BulkMeasure D.carrier)=
      ∫ z,(r*e)*F (anisotropicPull c r e z) ∂BulkMeasure D.carrier := by
    apply integral_congr_ae
    filter_upwards [hAE] with z hz
    change H1Mass D (localizedLift K β hβ u) z=Real.sqrt (r*e)*H1Mass J u (anisotropicPull c r e z) at hz
    rw [hz,mul_pow,Real.sq_sqrt (mul_nonneg hr.le he.le)]
    unfold F anisotropicPull localizedAxial
    rw [planeCart_x]
    ring
  rw [hEq,integral_const_mul]
  change r*e*(∫ z,F (anisotropicPull c r e z) ∂BulkMeasure (anisotropicRegion J c r e hr he).carrier)=∫ z,F z ∂BulkMeasure J.carrier
  rw [anisotropic_integral_pull J c r e hr he hF,←mul_assoc,mul_inv_cancel₀ (mul_ne_zero hr.ne' he.ne'),one_mul]
#print axioms localized_lift_weight_integral
end RobinFull
