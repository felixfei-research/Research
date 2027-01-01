import RobinLocalModeTrialReadouts
import RobinLocalizedLiftEnergy
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 1300000
def localizedModeFrequency (K:DiameterAlignedBody) (β:ℝ) (hβ:0<β) (s:ℝ):=
  movingFrequency (β*alignedThickness K) (localizedWidth K β hβ s)
def localizedModeMidline (K:DiameterAlignedBody) (β:ℝ) (hβ:0<β) (s:ℝ):=
  (localizedRoof K β hβ s+localizedFloor K β hβ s)/2
def localizedModeTrial (K:DiameterAlignedBody) (β:ℝ) (hβ:0<β) (g:ℝ→ℝ) (z:Point 2):=
  g (euclideanX z)*cos (localizedModeFrequency K β hβ (euclideanX z)*(euclideanY z-localizedModeMidline K β hβ (euclideanX z)))
theorem localized_mode_trial_value (K:DiameterAlignedBody) {β l t:ℝ} (hβ:0<β)
    {g f:ℝ→ℝ}
    (hf:∀ x,f x=g ((x-localizedCenter K β hβ)/alignedLocalizationRadius K β)/
      sqrt (alignedLocalizationRadius K β*alignedThickness K))
    (hSupp:∀ x∉Icc l t,f x=0)
    {z:Point 2} (hz:z∈(localizedRegion K β hβ).carrier) :
    sqrt (alignedLocalizationRadius K β*alignedThickness K)*
      localPhysicalTrial K β l t f (anisotropicPull (localizedCenter K β hβ) (alignedLocalizationRadius K β) (alignedThickness K) z)=
      localizedModeTrial K β hβ g z := by
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let c:=localizedCenter K β hβ
  let x:=euclideanX z
  let y:=euclideanY z
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have he:0<e:=(aligned_thickness_spec K).2.1
  have hS:0<sqrt (r*e):=Real.sqrt_pos.2 (mul_pos hr he)
  have hx:localizedAxial K β hβ x∈Ioo (0:ℝ) 1:=(localized_region_box K hβ hz).1
  have hP:planeCart (c+r*x) (e*y)∈(alignedRobinRegion K).carrier:=hz
  have hY:= (aligned_planar_mem.mp hP).2
  have hVal:=local_physical_trial_value (β:=β) K hSupp hx (Ioo_subset_Icc_self hY)
  change localPhysicalTrial K β l t f (planeCart (c+r*x) (e*y))=f (c+r*x)*sliceShiftMode (K.floor (c+r*x)) (K.roof (c+r*x)) β (e*y) at hVal
  have hk:=core_physical_frequency_formula K β hx
  change physicalCoreFrequency K β (c+r*x)=_ at hk
  change sqrt (r*e)*localPhysicalTrial K β l t f (planeCart (c+r*x) (e*y))=_
  rw [hVal,hf]
  have hX:(c+r*x-c)/r=x:=by field_simp [hr.ne'];ring
  rw [hX]
  unfold localizedModeTrial
  change sqrt (r*e)*(g x/sqrt (r*e)*sliceShiftMode (K.floor (c+r*x)) (K.roof (c+r*x)) β (e*y))=_
  unfold sliceShiftMode sliceCosMode
  change sqrt (r*e)*(g x/sqrt (r*e)*cos (_*(e*y-sliceCenter (K.floor (c+r*x)) (K.roof (c+r*x)))))=_
  rw [show evenRoot (sliceHalfWidth (K.floor (c+r*x)) (K.roof (c+r*x))*β)/sliceHalfWidth (K.floor (c+r*x)) (K.roof (c+r*x))=physicalCoreFrequency K β (c+r*x) from hk.symm]
  have hPhase:physicalCoreFrequency K β (c+r*x)*(e*y-sliceCenter (K.floor (c+r*x)) (K.roof (c+r*x)))=
      localizedModeFrequency K β hβ x*(y-localizedModeMidline K β hβ x):=by
    unfold physicalCoreFrequency localizedModeFrequency physicalCoreWidth localizedWidth localizedModeMidline localizedFloor localizedRoof sliceCenter
    simp only [localizedAxial]
    change movingFrequency (β*e) (K.width (c+r*x)/e)/e*(e*y-(K.floor (c+r*x)+K.roof (c+r*x))/2)=movingFrequency (β*e) (K.width (c+r*x)/e)*(y-(K.roof (c+r*x)/e+K.floor (c+r*x)/e)/2)
    field_simp [he.ne']
    <;> ring
  rw [hPhase]
  field_simp [hS.ne']
  <;> rfl
theorem localized_mode_trial_mass (K:DiameterAlignedBody) {β l t:ℝ} (hβ:0<β)
    {g f:ℝ→ℝ}
    (hf:∀ x,f x=g ((x-localizedCenter K β hβ)/alignedLocalizationRadius K β)/
      sqrt (alignedLocalizationRadius K β*alignedThickness K))
    (hSupp:∀ x∉Icc l t,f x=0)
    (v:H1 (alignedRobinRegion K))
    (hm:(H1Mass (alignedRobinRegion K) v:Point 2→ℝ)=ᵐ[BulkMeasure (alignedRobinRegion K).carrier] localPhysicalTrial K β l t f) :
    (H1Mass (localizedRegion K β hβ) (localizedLift K β hβ v):Point 2→ℝ)=ᵐ[BulkMeasure (localizedRegion K β hβ).carrier] localizedModeTrial K β hβ g := by
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let c:=localizedCenter K β hβ
  let D:=localizedRegion K β hβ
  let J:=alignedRobinRegion K
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have he:0<e:=(aligned_thickness_spec K).2.1
  have hPull:=measure_pull_congr _ _ _ (anisotropic_pull_cont c r e).measurable (anisotropic_bulk_map J c r e hr he) hm
  filter_upwards [anisotropic_normalized_mass_ae J c r e hr he v,hPull,ae_restrict_mem D.open_carrier.measurableSet] with z hz hM hZ
  change H1Mass D (localizedLift K β hβ v) z=sqrt (r*e)*H1Mass J v (anisotropicPull c r e z) at hz
  change H1Mass J v (anisotropicPull c r e z)=localPhysicalTrial K β l t f (anisotropicPull c r e z) at hM
  rw [hz,hM]
  exact localized_mode_trial_value K hβ hf hSupp hZ
#print axioms localized_mode_trial_value
#print axioms localized_mode_trial_mass
end RobinFull
