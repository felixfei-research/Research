import RobinBoundedThinReadout
import RobinAlignedWeakAxialTest
import RobinBoundedThinEndpointError
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
def boundedThinWidth (K : DiameterAlignedBody) (x : ℝ) :=
  alignedWidthExt K x/alignedThickness K
def boundedThinAxialCoeff (K : DiameterAlignedBody) (g : ℝ→ℝ) (x : ℝ) :=
  2*g x/boundedThinWidth K x
theorem bounded_thin_width_measurable (K : DiameterAlignedBody) : Measurable (boundedThinWidth K) :=
  ((aligned_roof_measurable K).sub (aligned_floor_measurable K)).div_const _
theorem bounded_thin_axial_coeff_measurable (K : DiameterAlignedBody) {g : ℝ→ℝ} (hg : Measurable g) :
    Measurable (boundedThinAxialCoeff K g) :=
  (hg.const_mul 2).div (bounded_thin_width_measurable K)
theorem bounded_thin_axial_coeff_eq (K : DiameterAlignedBody) (g : ℝ→ℝ) (z : Point 2) :
    boundedThinAxialCoeff K g (euclideanX z)=alignedThickness K*alignedEndpointBulkCoeff K g z := by
  unfold boundedThinAxialCoeff boundedThinWidth alignedEndpointBulkCoeff
  rw [div_div_eq_mul_div]
  ring
theorem bounded_thin_axial_equation (K : DiameterAlignedBody) {β E : ℝ} {u : H1 (alignedRobinRegion K)}
    (hu : WeakRobinEigen (alignedRobinCentered K) β E u) {g : ℝ→ℝ} (hg : ContDiff ℝ 1 g)
    {a C : ℝ} (ha : 0<a) (hC : 0≤C) (hb : ∀ x,|g x|≤C)
    (hs : ∀ x∉Icc a (1-a),g x=0) :
    let D:=boundedThinRegion K
    let w:=boundedThinLift K u
    let e:=alignedThickness K
    let R:= (∫ z,alignedEndpointDerivCoeff K g z*partialMap (alignedRobinRegion K).carrier 1 u.val z ∂BulkMeasure (alignedRobinRegion K).carrier)+
      ∫ z,(1-|alignedNy K z|)*g (euclideanX z)*H1Trace (alignedRobinCentered K) u z ∂alignedSurface K
    (∫ z,deriv g (euclideanX z)*partialMap D.carrier 0 w.val z ∂BulkMeasure D.carrier)+
      (β/e)*(∫ z,boundedThinAxialCoeff K g (euclideanX z)*H1Mass D w z ∂BulkMeasure D.carrier)+
      (β/Real.sqrt e)*R=E*(∫ z,g (euclideanX z)*H1Mass D w z ∂BulkMeasure D.carrier) := by
  dsimp only
  let J:=alignedRobinRegion K
  let D:=boundedThinRegion K
  let e:=alignedThickness K
  let w:=boundedThinLift K u
  have he : 0<e:=(aligned_thickness_spec K).2.1
  have hG:=aligned_weak_axial_test K hu hg
  have hP:=aligned_endpoint_H1_identity K u hg.continuous.measurable ha hC hb hs
  have hI := surface_cont_memLp (alignedRobinCentered K) (hg.continuous.comp euclideanX_lipschitz.continuous)
  have hT : Integrable (fun z=>g (euclideanX z)*H1Trace (alignedRobinCentered K) u z) (alignedSurface K) :=
    hI.integrable_mul (Lp.memLp _)
  have hT1 : Integrable (fun z=> |alignedNy K z| *(g (euclideanX z)*H1Trace (alignedRobinCentered K) u z)) (alignedSurface K) := by
    apply hT.bdd_mul' (c:=1) (continuous_abs.measurable.comp (aligned_Ny_measurable K)).aestronglyMeasurable
    filter_upwards [aligned_Ny_abs_le K] with z hz
    simpa [Real.norm_eq_abs] using hz
  have hT2 : Integrable (fun z=>(1-|alignedNy K z|)*(g (euclideanX z)*H1Trace (alignedRobinCentered K) u z)) (alignedSurface K) := by
    apply hT.bdd_mul' (c:=1) (measurable_const.sub (continuous_abs.measurable.comp (aligned_Ny_measurable K))).aestronglyMeasurable
    filter_upwards [aligned_Ny_abs_le K] with z hz
    change |1-abs (alignedNy K z)|≤1
    rw [abs_of_nonneg (sub_nonneg.mpr hz)]
    linarith [abs_nonneg (alignedNy K z)]
  have heT : (∫ z,g (euclideanX z)*H1Trace (alignedRobinCentered K) u z ∂alignedSurface K)=
      (∫ z,(|alignedNy K z| *g (euclideanX z))*H1Trace (alignedRobinCentered K) u z ∂alignedSurface K)+
      ∫ z,(1-|alignedNy K z|)*g (euclideanX z)*H1Trace (alignedRobinCentered K) u z ∂alignedSurface K := by
    simp_rw [mul_assoc]
    rw [←integral_add hT1 hT2]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by ring
  rw [heT,←hP] at hG
  rw [bounded_thin_lift_axial_test K u (hg.continuous_deriv (by norm_num)).measurable,
    bounded_thin_lift_mass_test K u (bounded_thin_axial_coeff_measurable K hg.continuous.measurable),
    bounded_thin_lift_mass_test K u hg.continuous.measurable]
  simp_rw [bounded_thin_axial_coeff_eq,mul_assoc]
  rw [integral_const_mul]
  have hS : Real.sqrt e≠0 := (Real.sqrt_pos.2 he).ne'
  have hEq : β/e*((Real.sqrt e)⁻¹*e)=β/Real.sqrt e:=by field_simp [he.ne',hS]
  dsimp [e] at hEq
  let A := ∫ z,deriv g (euclideanX z)*partialMap J.carrier 0 u.val z ∂BulkMeasure J.carrier
  let B := ∫ z,alignedEndpointBulkCoeff K g z*H1Mass J u z ∂BulkMeasure J.carrier
  let C' := ∫ z,alignedEndpointDerivCoeff K g z*partialMap J.carrier 1 u.val z ∂BulkMeasure J.carrier
  let D' := ∫ z,(1-|alignedNy K z|)*g (euclideanX z)*H1Trace (alignedRobinCentered K) u z ∂alignedSurface K
  let F' := ∫ z,g (euclideanX z)*H1Mass J u z ∂BulkMeasure J.carrier
  have hEq' : (∫ z,(1-|alignedNy K z|)*(g (euclideanX z)*H1Trace (alignedRobinCentered K) u z) ∂alignedSurface K)=D' := by
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by simp only [D'];ring
  rw [hEq']
  change (Real.sqrt e)⁻¹*A+(β/e)*((Real.sqrt e)⁻¹*(e*B))+(β/Real.sqrt e)*(C'+D')=
    E*((Real.sqrt e)⁻¹*F')
  change A+β*((B+C')+D')=E*F' at hG
  have hT' : (β/e)*((Real.sqrt e)⁻¹*(e*B))=(β/Real.sqrt e)*B := by
    field_simp [he.ne',hS]
  rw [hT']
  rw [div_eq_mul_inv]
  linear_combination (Real.sqrt e)⁻¹*hG
#print axioms bounded_thin_width_measurable
#print axioms bounded_thin_axial_coeff_measurable
#print axioms bounded_thin_axial_coeff_eq
#print axioms bounded_thin_axial_equation
end RobinFull
