import RobinDivergentPairCompact
import RobinMovingFrequency
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 1500000
def localizedRemainder (K:DiameterAlignedBody) (β:ℝ) (hβ:0<β) (u:H1 (alignedRobinRegion K)) :
    Lp ℝ 2 (volume:Measure (Point 2)) :=
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let c:=localizedCenter K β hβ
  let J:=alignedRobinRegion K
  zeroExtendLp (localizedRegion K β hβ)
    (Real.sqrt (r*e) • anisotropicBulkPull J c r e (aligned_localization_radius_pos K hβ)
      (aligned_thickness_spec K).2.1 (alignedRemainderLp K β (H1Mass J u)))
def localizedMode (K:DiameterAlignedBody) (β:ℝ) (hβ:0<β) (z:Point 2) :=
  Real.cos (movingFrequency (β*alignedThickness K) (localizedWidth K β hβ (euclideanX z)) *
    (euclideanY z-(localizedRoof K β hβ (euclideanX z)+localizedFloor K β hβ (euclideanX z))/2))
def localizedCoeff (K:DiameterAlignedBody) (β:ℝ) (hβ:0<β) (u:H1 (alignedRobinRegion K)) (s:ℝ) :=
  Real.sqrt (alignedLocalizationRadius K β*alignedThickness K)*
    alignedFiberCoeff K β (H1Mass (alignedRobinRegion K) u) (localizedAxial K β hβ s)
theorem localized_remainder_norm_sq (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) (u:H1 (alignedRobinRegion K)) :
    ‖localizedRemainder K β hβ u‖^2=‖alignedRemainderLp K β (H1Mass (alignedRobinRegion K) u)‖^2 := by
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  have hr:=aligned_localization_radius_pos K hβ
  have he:0<e:=(aligned_thickness_spec K).2.1
  unfold localizedRemainder
  dsimp only
  rw [zero_extend_norm,norm_smul,Real.norm_of_nonneg (Real.sqrt_nonneg _),mul_pow,
    Real.sq_sqrt (mul_nonneg hr.le he.le),anisotropic_bulk_pull_sq,←mul_assoc,mul_inv_cancel₀ (mul_ne_zero hr.ne' he.ne'),one_mul]
theorem localized_mode_readout (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) {z:Point 2}
    (hz:z∈(localizedRegion K β hβ).carrier) :
    alignedFiberMode K β (euclideanCoordinates (anisotropicPull (localizedCenter K β hβ) (alignedLocalizationRadius K β) (alignedThickness K) z))=localizedMode K β hβ z := by
  have hX:localizedAxial K β hβ (euclideanX z)∈Ioo (0:ℝ) 1:=(localized_region_box K hβ hz).1
  have he:0<alignedThickness K:=(aligned_thickness_spec K).2.1
  have hW:=aligned_width_positive K hX
  unfold alignedFiberMode localizedMode localizedWidth localizedRoof localizedFloor movingFrequency sliceShiftMode sliceCosMode sliceHalfWidth sliceCenter
  change Real.cos ((evenRoot ((alignedRoofExt K (localizedAxial K β hβ (euclideanX z))-alignedFloorExt K (localizedAxial K β hβ (euclideanX z)))/2*β)/
    ((alignedRoofExt K (localizedAxial K β hβ (euclideanX z))-alignedFloorExt K (localizedAxial K β hβ (euclideanX z)))/2))*
      (alignedThickness K*euclideanY z-(alignedFloorExt K (localizedAxial K β hβ (euclideanX z))+alignedRoofExt K (localizedAxial K β hβ (euclideanX z)))/2))=_
  simp only [alignedRoofExt,alignedFloorExt,Set.piecewise,hX,if_true,DiameterAlignedBody.width]
  congr 1
  rw [show β*alignedThickness K*((K.roof (localizedAxial K β hβ (euclideanX z))-K.floor (localizedAxial K β hβ (euclideanX z)))/alignedThickness K)/2 =
      (K.roof (localizedAxial K β hβ (euclideanX z))-K.floor (localizedAxial K β hβ (euclideanX z)))/2*β by field_simp [he.ne']]
  field_simp [he.ne',hW.ne']
  <;> ring
theorem localized_remainder_ae (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) (u:H1 (alignedRobinRegion K)) :
    ∀ᵐ z ∂(volume:Measure (Point 2)),z∈(localizedRegion K β hβ).carrier→
      localizedRemainder K β hβ u z=globalH1Mass (localizedRegion K β hβ) (localizedLift K β hβ u) z-
        localizedCoeff K β hβ u (euclideanX z)*localizedMode K β hβ z := by
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let c:=localizedCenter K β hβ
  let J:=alignedRobinRegion K
  let D:=localizedRegion K β hβ
  let hr:=aligned_localization_radius_pos K hβ
  let he:0<e:=(aligned_thickness_spec K).2.1
  let f:=H1Mass J u
  let V:=alignedRemainderLp K β f
  let P:=anisotropicBulkPull J c r e hr he V
  let U:=localizedLift K β hβ u
  have hQ:Measure.QuasiMeasurePreserving (anisotropicPull c r e) (BulkMeasure D.carrier) (BulkMeasure J.carrier) :=by
    refine ⟨(anisotropic_pull_cont c r e).measurable,?_⟩
    change Measure.map (anisotropicPull c r e) (BulkMeasure (anisotropicRegion J c r e hr he).carrier) ≪ BulkMeasure J.carrier
    rw [anisotropic_bulk_map J c r e hr he]
    exact Measure.smul_absolutelyContinuous
  have hV:=hQ.ae (aligned_remainderLp_ae K β f)
  have hR:(Real.sqrt (r*e)•P:BulkL2 D.carrier)=ᵐ[BulkMeasure D.carrier]
      fun z=>Real.sqrt (r*e)*alignedBulkRemainder K β f (anisotropicPull c r e z) := by
    filter_upwards [Lp.coeFn_smul (Real.sqrt (r*e)) P,anisotropic_bulk_pull_ae J c r e hr he V,hV] with z h1 h2 h3
    rw [h1,Pi.smul_apply,smul_eq_mul,h2,h3]
  have hU:=anisotropic_normalized_mass_ae J c r e hr he u
  have hEq:∀ᵐ z ∂BulkMeasure D.carrier,(Real.sqrt (r*e)•P:BulkL2 D.carrier) z=
        H1Mass D U z-localizedCoeff K β hβ u (euclideanX z)*localizedMode K β hβ z := by
    filter_upwards [hR,hU,ae_restrict_mem D.open_carrier.measurableSet] with z h1 h2 hz
    change H1Mass D U z=Real.sqrt (r*e)*f (anisotropicPull c r e z) at h2
    rw [h1,h2,←localized_mode_readout K hβ hz]
    unfold alignedBulkRemainder alignedFiberRemainder localizedCoeff
    rw [show planeCart (euclideanCoordinates (anisotropicPull c r e z)).1 (euclideanCoordinates (anisotropicPull c r e z)).2=anisotropicPull c r e z from euclideanCoordinates.symm_apply_apply _]
    change Real.sqrt (r*e)*(f (anisotropicPull c r e z)-alignedFiberCoeff K β f (euclideanX (anisotropicPull c r e z))*_)=_
    rw [show euclideanX (anisotropicPull c r e z)=localizedAxial K β hβ (euclideanX z) by simp [anisotropicPull,localizedAxial,c,r,planeCart_x]]
    ring
  have hGlobal:∀ᵐ z ∂volume,z∈D.carrier→(Real.sqrt (r*e)•P:BulkL2 D.carrier) z=
        H1Mass D U z-localizedCoeff K β hβ u (euclideanX z)*localizedMode K β hβ z:=
    (ae_restrict_iff' D.open_carrier.measurableSet).mp hEq
  filter_upwards [zero_extend_ae D (Real.sqrt (r*e)•P),zero_extend_ae D (H1Mass D U),hGlobal] with z h1 h2 h3 hz
  change zeroExtendLp D (Real.sqrt (r*e)•P) z=zeroExtendLp D (H1Mass D U) z-_
  rw [h1,h2,indicator_of_mem hz,indicator_of_mem hz]
  exact h3 hz
#print axioms localized_remainder_norm_sq
#print axioms localized_mode_readout
#print axioms localized_remainder_ae
end RobinFull
