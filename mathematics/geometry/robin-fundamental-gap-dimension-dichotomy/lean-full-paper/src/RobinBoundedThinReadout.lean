import RobinAnisotropicIntegral
import RobinBoundedThinEigenEnergy
import RobinAlignedEndpointWeights
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1150000
theorem bounded_thin_pull_integral (K : DiameterAlignedBody) {f : Point 2→ℝ} (hf : Measurable f) :
    (∫ z,f (anisotropicPull 0 1 (alignedThickness K) z) ∂BulkMeasure (boundedThinRegion K).carrier)=
      (alignedThickness K)⁻¹*(∫ z,f z ∂BulkMeasure (alignedRobinRegion K).carrier) := by
  simpa only [one_mul] using anisotropic_integral_pull (alignedRobinRegion K) 0 1 (alignedThickness K) zero_lt_one
    (aligned_thickness_spec K).2.1 hf
theorem bounded_thin_lift_mass_test (K : DiameterAlignedBody) (u : H1 (alignedRobinRegion K))
    {g : ℝ→ℝ} (hg : Measurable g) :
    (∫ z,g (euclideanX z)*H1Mass (boundedThinRegion K) (boundedThinLift K u) z ∂BulkMeasure (boundedThinRegion K).carrier)=
      (Real.sqrt (alignedThickness K))⁻¹*(∫ z,g (euclideanX z)*H1Mass (alignedRobinRegion K) u z ∂BulkMeasure (alignedRobinRegion K).carrier) := by
  let J:=alignedRobinRegion K
  let D:=boundedThinRegion K
  let e:=alignedThickness K
  have he : 0<e:=(aligned_thickness_spec K).2.1
  have hAE:=anisotropic_normalized_mass_ae J 0 1 e zero_lt_one he u
  simp only [one_mul] at hAE
  have hEq : (∫ z,g (euclideanX z)*H1Mass D (boundedThinLift K u) z ∂BulkMeasure D.carrier)=
      ∫ z,Real.sqrt e*((fun z=>g (euclideanX z)*H1Mass J u z) (anisotropicPull 0 1 e z)) ∂BulkMeasure D.carrier := by
    apply integral_congr_ae
    filter_upwards [hAE] with z hz
    change H1Mass D (boundedThinLift K u) z=Real.sqrt e*H1Mass J u (anisotropicPull 0 1 e z) at hz
    rw [hz]
    simp [anisotropicPull,planeCart_x];ring
  have hMe : Measurable (fun z=>g (euclideanX z)*H1Mass J u z):=(hg.comp euclideanX_lipschitz.continuous.measurable).mul (Lp.stronglyMeasurable _).measurable
  rw [hEq,integral_const_mul,bounded_thin_pull_integral K hMe]
  have hS:=Real.sq_sqrt he.le
  have hC : Real.sqrt e*e⁻¹=(Real.sqrt e)⁻¹ := by
    field_simp [he.ne',(Real.sqrt_pos.2 he).ne'];nlinarith
  rw [←mul_assoc,hC]
theorem bounded_thin_lift_axial_test (K : DiameterAlignedBody) (u : H1 (alignedRobinRegion K))
    {g : ℝ→ℝ} (hg : Measurable g) :
    (∫ z,g (euclideanX z)*partialMap (boundedThinRegion K).carrier 0 (boundedThinLift K u).val z ∂BulkMeasure (boundedThinRegion K).carrier)=
      (Real.sqrt (alignedThickness K))⁻¹*(∫ z,g (euclideanX z)*partialMap (alignedRobinRegion K).carrier 0 u.val z ∂BulkMeasure (alignedRobinRegion K).carrier) := by
  let J:=alignedRobinRegion K
  let D:=boundedThinRegion K
  let e:=alignedThickness K
  have he : 0<e:=(aligned_thickness_spec K).2.1
  have hAE:=anisotropic_normalized_partial_ae J 0 1 e zero_lt_one he u 0
  simp [anisotropicFactor] at hAE
  have hEq : (∫ z,g (euclideanX z)*partialMap D.carrier 0 (boundedThinLift K u).val z ∂BulkMeasure D.carrier)=
      ∫ z,Real.sqrt e*((fun z=>g (euclideanX z)*partialMap J.carrier 0 u.val z) (anisotropicPull 0 1 e z)) ∂BulkMeasure D.carrier := by
    apply integral_congr_ae
    filter_upwards [hAE] with z hz
    change partialMap D.carrier 0 (boundedThinLift K u).val z=Real.sqrt e*partialMap J.carrier 0 u.val (anisotropicPull 0 1 e z) at hz
    rw [hz]
    simp [anisotropicPull,planeCart_x];ring
  have hMe : Measurable (fun z=>g (euclideanX z)*partialMap J.carrier 0 u.val z):=(hg.comp euclideanX_lipschitz.continuous.measurable).mul (Lp.stronglyMeasurable _).measurable
  rw [hEq,integral_const_mul,bounded_thin_pull_integral K hMe]
  have hS:=Real.sq_sqrt he.le
  have hC : Real.sqrt e*e⁻¹=(Real.sqrt e)⁻¹ := by
    field_simp [he.ne',(Real.sqrt_pos.2 he).ne'];nlinarith
  rw [←mul_assoc,hC]
#print axioms bounded_thin_pull_integral
#print axioms bounded_thin_lift_mass_test
#print axioms bounded_thin_lift_axial_test
end RobinFull
