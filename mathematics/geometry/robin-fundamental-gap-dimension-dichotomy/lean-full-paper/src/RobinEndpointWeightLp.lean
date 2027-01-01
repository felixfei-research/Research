import RobinEndpointWeightConvergence
import RobinStripSlab
import RobinBoundedLimitL2
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem localized_endpoint_weights_measurable (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) {g:ℝ→ℝ} (hg:Measurable g) :
    Measurable ((localizedRegion K β hβ).carrier.indicator (localizedEndpointBulkWeight K β hβ g)) ∧
    Measurable ((localizedRegion K β hβ).carrier.indicator (localizedEndpointDerivWeight K β hβ g)) := by
  let D:=localizedRegion K β hβ
  let e:=alignedThickness K
  let X (z:Point 2):=localizedAxial K β hβ (euclideanX z)
  let R (z:Point 2):=alignedRoofExt K (X z)/e
  let F (z:Point 2):=alignedFloorExt K (X z)/e
  have hX:Measurable X:=(continuous_const.add (continuous_const.mul euclideanX_lipschitz.continuous)).measurable
  have hR:Measurable R:=((aligned_roof_measurable K).comp hX).div_const _
  have hF:Measurable F:=((aligned_floor_measurable K).comp hX).div_const _
  have hG:Measurable (fun z=>g (euclideanX z)):=hg.comp euclideanX_lipschitz.continuous.measurable
  have H1:Measurable (D.carrier.indicator (fun z=>2*g (euclideanX z)/(R z-F z))):=
    ((measurable_const.mul hG).div (hR.sub hF)).indicator D.open_carrier.measurableSet
  have H2:Measurable (D.carrier.indicator (fun z=>g (euclideanX z)*(2*euclideanY z-R z-F z)/(R z-F z))):=
    (hG.mul (((measurable_const.mul euclideanY_lipschitz.continuous.measurable).sub hR).sub hF) |>.div (hR.sub hF)).indicator D.open_carrier.measurableSet
  constructor
  · convert H1 using 1
    funext z
    by_cases hz:z∈D.carrier
    · have hI:X z∈Ioo (0:ℝ) 1:=(localized_region_box K hβ hz).1
      change D.carrier.indicator _ z=D.carrier.indicator _ z
      rw [indicator_of_mem hz,indicator_of_mem hz]
      simp [localizedEndpointBulkWeight,R,F,alignedRoofExt,alignedFloorExt,hI,localized_width_eq_graphs,X,localizedRoof,localizedFloor,e]
    · change D.carrier.indicator _ z=D.carrier.indicator _ z
      simp [hz]
  · convert H2 using 1
    funext z
    by_cases hz:z∈D.carrier
    · have hI:X z∈Ioo (0:ℝ) 1:=(localized_region_box K hβ hz).1
      change D.carrier.indicator _ z=D.carrier.indicator _ z
      rw [indicator_of_mem hz,indicator_of_mem hz]
      simp [localizedEndpointDerivWeight,R,F,alignedRoofExt,alignedFloorExt,hI,localized_width_eq_graphs,X,localizedRoof,localizedFloor,e]
    · change D.carrier.indicator _ z=D.carrier.indicator _ z
      simp [hz]
theorem localized_endpoint_weight_bounds (K:DiameterAlignedBody) {β l t G:ℝ} (hβ:0<β)
    (hG:0≤G) {g:ℝ→ℝ} (hg:∀ x,|g x|≤G) (hs:∀ x∉Icc l t,g x=0)
    (hW:∀ x∈Icc l t,1/2≤localizedWidth K β hβ x) :
    ∀ z:Point 2,
      |(localizedRegion K β hβ).carrier.indicator (localizedEndpointBulkWeight K β hβ g) z|≤4*G ∧
      |(localizedRegion K β hβ).carrier.indicator (localizedEndpointDerivWeight K β hβ g) z|≤G ∧
      (z∉stripSlab l t→
       (localizedRegion K β hβ).carrier.indicator (localizedEndpointBulkWeight K β hβ g) z=0 ∧
       (localizedRegion K β hβ).carrier.indicator (localizedEndpointDerivWeight K β hβ g) z=0) := by
  let D:=localizedRegion K β hβ
  intro z
  by_cases hz:z∈D.carrier
  · have hY:= (localized_region_box K hβ hz).2
    let x:=euclideanX z
    let y:=euclideanY z
    have hI:planeCart x y∈D.carrier:=by simpa only [x,y,planeCart_reconstruct] using hz
    rw [localized_region_mem K hβ] at hI
    change |D.carrier.indicator _ z|≤_ ∧ |D.carrier.indicator _ z|≤_ ∧ (z∉stripSlab l t→D.carrier.indicator _ z=0 ∧ D.carrier.indicator _ z=0)
    simp only [indicator_of_mem hz]
    by_cases hx:x∈Icc l t
    · have hW':0<localizedWidth K β hβ x:=by linarith [hW x hx]
      have hW'':localizedWidth K β hβ x=localizedRoof K β hβ x-localizedFloor K β hβ x:=localized_width_eq_graphs K hβ x
      refine ⟨?_,?_,fun h=>False.elim (h ⟨hx,hY⟩)⟩
      · change |2*g x/localizedWidth K β hβ x|≤_
        rw [abs_div,abs_of_pos hW',abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
        apply (div_le_iff₀ hW').mpr
        have H:=mul_le_mul_of_nonneg_left (hW x hx) (show 0≤4*G by positivity)
        linarith [hg x]
      · change |g x*(2*y-localizedRoof K β hβ x-localizedFloor K β hβ x)/localizedWidth K β hβ x|≤_
        rw [abs_div,abs_of_pos hW',abs_mul]
        have H:|2*y-localizedRoof K β hβ x-localizedFloor K β hβ x|≤localizedWidth K β hβ x:=by
          rw [hW'']
          exact abs_le.mpr ⟨by linarith [hI.2.1],by linarith [hI.2.2]⟩
        exact (div_le_iff₀ hW').mpr (mul_le_mul (hg x) H (abs_nonneg _) hG)
    · simp [localizedEndpointBulkWeight,localizedEndpointDerivWeight,show g (euclideanX z)=0 from hs x hx,hG,show 0≤4*G by positivity]
  · change |D.carrier.indicator _ z|≤_ ∧ |D.carrier.indicator _ z|≤_ ∧ _
    simp [hz,hG,show 0≤4*G by positivity,D] 
#print axioms localized_endpoint_weights_measurable
#print axioms localized_endpoint_weight_bounds
end RobinFull
