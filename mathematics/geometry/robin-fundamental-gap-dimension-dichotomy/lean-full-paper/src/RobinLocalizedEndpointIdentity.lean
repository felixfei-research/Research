import RobinLocalizedEndpointTrace
import RobinAlignedEndpointH1
import RobinBoundedThinReadout
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 2100000
def localizedEndpointBulkWeight (K:DiameterAlignedBody) (β:ℝ) (hβ:0<β) (g:ℝ→ℝ) (z:Point 2):=
  2*g (euclideanX z)/localizedWidth K β hβ (euclideanX z)
def localizedEndpointDerivWeight (K:DiameterAlignedBody) (β:ℝ) (hβ:0<β) (g:ℝ→ℝ) (z:Point 2):=
  g (euclideanX z)*(2*euclideanY z-localizedRoof K β hβ (euclideanX z)-localizedFloor K β hβ (euclideanX z))/localizedWidth K β hβ (euclideanX z)
theorem localized_endpoint_test_readout (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) (u:H1 (alignedRobinRegion K)) (i:Fin 2)
    {g:ℝ→ℝ} (hg:Measurable g) :
    (∫ s,g s*localizedEndpointTrace K β hβ u i s)=
      (Real.sqrt (alignedLocalizationRadius K β*alignedThickness K)/alignedLocalizationRadius K β)*
        (∫ x in Ioo (0:ℝ) 1,g ((x-localizedCenter K β hβ)/alignedLocalizationRadius K β)*
          H1Trace (alignedRobinCentered K) u (endpointMap K i x)) := by
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let c:=localizedCenter K β hβ
  have hr:0<r:=aligned_localization_radius_pos K hβ
  let F (x:ℝ):= (Ioo (0:ℝ) 1).indicator (fun x=>g ((x-c)/r)*H1Trace (alignedRobinCentered K) u (endpointMap K i x)) x
  have hF:Measurable F:=((hg.comp ((continuous_id.sub continuous_const).div_const _).measurable).mul
    ((Lp.stronglyMeasurable (H1Trace (alignedRobinCentered K) u)).measurable.comp (endpoint_map_measurable K i))).indicator measurableSet_Ioo
  have heq:(fun s=>g s*localizedEndpointTrace K β hβ u i s)=(fun s=>Real.sqrt (r*e)*F (c+r*s)) := by
    funext s
    by_cases hs:s∈localizedProjection K β hβ
    · unfold localizedEndpointTrace F
      rw [indicator_of_mem hs,indicator_of_mem (show c+r*s∈Ioo (0:ℝ) 1 from hs),
        show (c+r*s-c)/r=s by field_simp [hr.ne'];ring]
      unfold localizedAxial
      change _=Real.sqrt (r*e)*(g s*H1Trace (alignedRobinCentered K) u (endpointMap K i (c+r*s)))
      ring
    · unfold localizedEndpointTrace F
      rw [indicator_of_notMem hs,indicator_of_notMem (show c+r*s∉Ioo (0:ℝ) 1 from hs),mul_zero,mul_zero]
  rw [heq,integral_const_mul,affine_forward_integral hF c r hr,integral_indicator measurableSet_Ioo]
  dsimp [r,e,c]
  ring
theorem localized_endpoint_identity (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) (u:H1 (alignedRobinRegion K))
    {g:ℝ→ℝ} (hg:Measurable g) {a C:ℝ} (ha:0<a) (hC:0≤C)
    (hb:∀ s,|g s|≤C)
    (hs:∀ x∉Icc a (1-a),g ((x-localizedCenter K β hβ)/alignedLocalizationRadius K β)=0) :
    let D:=localizedRegion K β hβ
    let U:=localizedLift K β hβ u
    (∫ s,g s*localizedEndpointTrace K β hβ u 0 s)+(∫ s,g s*localizedEndpointTrace K β hβ u 1 s)=
      (∫ z,localizedEndpointBulkWeight K β hβ g z*H1Mass D U z ∂BulkMeasure D.carrier)+
      ∫ z,localizedEndpointDerivWeight K β hβ g z*partialMap D.carrier 1 U.val z ∂BulkMeasure D.carrier := by
  dsimp only
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let c:=localizedCenter K β hβ
  let J:=alignedRobinRegion K
  let D:=localizedRegion K β hβ
  let U:=localizedLift K β hβ u
  let P:=alignedRobinCentered K
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have he:0<e:=(aligned_thickness_spec K).2.1
  let f (x:ℝ):=g ((x-c)/r)
  have hf:Measurable f:=hg.comp ((continuous_id.sub continuous_const).div_const _).measurable
  have h:=aligned_endpoint_H1_identity K u hf ha hC (fun x=>hb _) hs
  have hI:Integrable (fun z=>f (euclideanX z)*H1Trace P u z) (alignedSurface K):=
    ((Lp.memLp (H1Trace P u)).integrable (by norm_num)).bdd_mul'
      (hf.comp euclideanX_lipschitz.continuous.measurable).aestronglyMeasurable (ae_of_all _ fun x=>hb _)
  have hMe:Measurable (fun z=>f (euclideanX z)*H1Trace P u z):=(hf.comp euclideanX_lipschitz.continuous.measurable).mul (Lp.stronglyMeasurable (H1Trace P u)).measurable
  have HH:=aligned_projected_surface_readout K hMe hI
  change _=(∫ x in Ioo (0:ℝ) 1,f x*H1Trace P u (endpointMap K 1 x))+(∫ x in Ioo (0:ℝ) 1,f x*H1Trace P u (endpointMap K 0 x)) at HH
  have hEq:(∫ z,|alignedNy K z| *f (euclideanX z)*H1Trace P u z ∂alignedSurface K)=
      (∫ x in Ioo (0:ℝ) 1,f x*H1Trace P u (endpointMap K 1 x))+(∫ x in Ioo (0:ℝ) 1,f x*H1Trace P u (endpointMap K 0 x)) := by
    rw [←HH]
    apply integral_congr_ae
    exact ae_of_all _ fun z=>by ring
  rw [hEq] at h
  rw [localized_endpoint_test_readout K hβ u 0 hg,localized_endpoint_test_readout K hβ u 1 hg,←mul_add,add_comm (∫ x in Ioo (0:ℝ) 1,g ((x-c)/r)*H1Trace P u (endpointMap K 0 x))]
  change Real.sqrt (r*e)/r*((∫ x in Ioo (0:ℝ) 1,f x*H1Trace P u (endpointMap K 1 x))+(∫ x in Ioo (0:ℝ) 1,f x*H1Trace P u (endpointMap K 0 x)))=_
  rw [←h,mul_add]
  have hB:Measurable (fun z=>alignedEndpointBulkCoeff K f z*H1Mass J u z):=(aligned_endpoint_bulk_measurable K hf).mul (Lp.stronglyMeasurable (H1Mass J u)).measurable
  have hQ:Measurable (fun z=>alignedEndpointDerivCoeff K f z*partialMap J.carrier 1 u.val z):=(aligned_endpoint_deriv_measurable K hf).mul (Lp.stronglyMeasurable (partialMap J.carrier 1 u.val)).measurable
  have hX (z:Point 2):euclideanX (anisotropicPull c r e z)=localizedAxial K β hβ (euclideanX z):=by simp [anisotropicPull,localizedAxial,c,r,planeCart_x]
  have hY (z:Point 2):euclideanY (anisotropicPull c r e z)=e*euclideanY z:=by simp [anisotropicPull,planeCart_y]
  have hfEq (z:Point 2):f (euclideanX (anisotropicPull c r e z))=g (euclideanX z):=by
    unfold f
    rw [hX]
    change g ((c+r*euclideanX z-c)/r)=_
    congr 1;field_simp [hr.ne'];ring
  have hB' : (∫ z,localizedEndpointBulkWeight K β hβ g z*H1Mass D U z ∂BulkMeasure D.carrier)=
      ∫ z,Real.sqrt (r*e)*e*(alignedEndpointBulkCoeff K f (anisotropicPull c r e z)*H1Mass J u (anisotropicPull c r e z)) ∂BulkMeasure D.carrier := by
    apply integral_congr_ae
    filter_upwards [anisotropic_normalized_mass_ae J c r e hr he u,ae_restrict_mem D.open_carrier.measurableSet] with z hz hZ
    change H1Mass D U z=Real.sqrt (r*e)*H1Mass J u (anisotropicPull c r e z) at hz
    have hI:euclideanX (anisotropicPull c r e z)∈Ioo (0:ℝ) 1:=by rw [hX];exact (localized_region_box K hβ hZ).1
    rw [hz]
    unfold alignedEndpointBulkCoeff alignedWidthExt localizedEndpointBulkWeight
    rw [hfEq,hX]
    have hi':localizedAxial K β hβ (euclideanX z)∈Ioo (0:ℝ) 1:=(localized_region_box K hβ hZ).1
    simp only [alignedRoofExt,alignedFloorExt,Set.piecewise,hi',if_true,localizedWidth,DiameterAlignedBody.width]
    have hW:=aligned_width_positive K ((localized_region_box K hβ hZ).1)
    dsimp [e] at *; field_simp [he.ne',sub_ne_zero.mpr hW.ne']
    <;> ring
  have hQ' : (∫ z,localizedEndpointDerivWeight K β hβ g z*partialMap D.carrier 1 U.val z ∂BulkMeasure D.carrier)=
      ∫ z,Real.sqrt (r*e)*e*(alignedEndpointDerivCoeff K f (anisotropicPull c r e z)*partialMap J.carrier 1 u.val (anisotropicPull c r e z)) ∂BulkMeasure D.carrier := by
    apply integral_congr_ae
    filter_upwards [anisotropic_normalized_partial_ae J c r e hr he u 1,ae_restrict_mem D.open_carrier.measurableSet] with z hz hZ
    change partialMap D.carrier 1 U.val z=Real.sqrt (r*e)*anisotropicFactor r e 1*partialMap J.carrier 1 u.val (anisotropicPull c r e z) at hz
    have hI:euclideanX (anisotropicPull c r e z)∈Ioo (0:ℝ) 1:=by rw [hX];exact (localized_region_box K hβ hZ).1
    rw [hz]
    unfold alignedEndpointDerivCoeff alignedWidthExt localizedEndpointDerivWeight
    rw [hfEq,hX,hY]
    have hi':localizedAxial K β hβ (euclideanX z)∈Ioo (0:ℝ) 1:=(localized_region_box K hβ hZ).1
    simp only [alignedRoofExt,alignedFloorExt,Set.piecewise,hi',if_true,localizedWidth,DiameterAlignedBody.width,
      localizedRoof,localizedFloor,anisotropicFactor,show (1:Fin 2)≠0 by decide,if_false]
    have hW:=aligned_width_positive K ((localized_region_box K hβ hZ).1)
    dsimp [e] at *; field_simp [he.ne',sub_ne_zero.mpr hW.ne']
    <;> ring
  rw [hB',hQ',integral_const_mul,integral_const_mul]
  have hbI:=anisotropic_integral_pull J c r e hr he hB
  have hqI:=anisotropic_integral_pull J c r e hr he hQ
  change (∫ z,alignedEndpointBulkCoeff K f (anisotropicPull c r e z)*H1Mass J u (anisotropicPull c r e z) ∂BulkMeasure D.carrier)=_ at hbI
  change (∫ z,alignedEndpointDerivCoeff K f (anisotropicPull c r e z)*partialMap J.carrier 1 u.val (anisotropicPull c r e z) ∂BulkMeasure D.carrier)=_ at hqI
  rw [hbI,hqI]
  field_simp [hr.ne',he.ne']
  <;> ring
#print axioms localized_endpoint_test_readout
#print axioms localized_endpoint_identity
end RobinFull
