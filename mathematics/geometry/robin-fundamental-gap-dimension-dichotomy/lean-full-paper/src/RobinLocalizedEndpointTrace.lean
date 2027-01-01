import RobinLocalizedTraceEnergy
import RobinLocalizedSublevels
import RobinLocalizedFluxSmall
import RobinAlignedEndpointSurface
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem affine_forward_integral {f:ℝ→ℝ} (hf:Measurable f) (c r:ℝ) (hr:0<r) :
    (∫ s,f (c+r*s))=r⁻¹*(∫ x,f x) := by
  have H:=affine_test_integral (f:=fun s=>f (c+r*s)) (hf.comp (continuous_const.add (continuous_const.mul continuous_id)).measurable) c r hr
  have he:(fun x=>f (c+r*((x-c)/r)))=f:=by funext x;congr 1;field_simp [hr.ne'];ring
  rw [he] at H
  rw [H,←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
def endpointMap (K:DiameterAlignedBody) (i:Fin 2):ℝ→Point 2:=![alignedFloorMap K,alignedRoofMap K] i
theorem endpoint_map_measurable (K:DiameterAlignedBody) (i:Fin 2):Measurable (endpointMap K i):=by
  fin_cases i
  · exact aligned_floor_map_measurable K
  · exact aligned_roof_map_measurable K
def localizedEndpointTrace (K:DiameterAlignedBody) (β:ℝ) (hβ:0<β)
    (u:H1 (alignedRobinRegion K)) (i:Fin 2) (s:ℝ) :=
  (localizedProjection K β hβ).indicator (fun s=>Real.sqrt (alignedLocalizationRadius K β*alignedThickness K)*
     H1Trace (alignedRobinCentered K) u (endpointMap K i (localizedAxial K β hβ s))) s
theorem localized_endpoint_trace_measurable (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β)
    (u:H1 (alignedRobinRegion K)) (i:Fin 2) :Measurable (localizedEndpointTrace K β hβ u i) := by
  have hX:Measurable (localizedAxial K β hβ):=(continuous_const.add (continuous_const.mul continuous_id)).measurable
  unfold localizedEndpointTrace localizedProjection
  exact (measurable_const.mul ((Lp.stronglyMeasurable (H1Trace (alignedRobinCentered K) u)).measurable.comp
    ((endpoint_map_measurable K i).comp hX))).indicator (hX measurableSet_Ioo)
theorem localized_trace_endpoint_sq (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) (u:H1 (alignedRobinRegion K)) (i:Fin 2) :
    (∫ s,(localizedEndpointTrace K β hβ u i s)^2)=
      alignedThickness K*(∫ x in Ioo (0:ℝ) 1,(H1Trace (alignedRobinCentered K) u (endpointMap K i x))^2) := by
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let c:=localizedCenter K β hβ
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have he:0<e:=(aligned_thickness_spec K).2.1
  let F (x:ℝ):= (Ioo (0:ℝ) 1).indicator (fun x=>(H1Trace (alignedRobinCentered K) u (endpointMap K i x))^2) x
  have hF:Measurable F:=(((Lp.stronglyMeasurable (H1Trace (alignedRobinCentered K) u)).measurable.comp (endpoint_map_measurable K i)).pow_const 2).indicator measurableSet_Ioo
  have hEq:(fun s=>(localizedEndpointTrace K β hβ u i s)^2)=(fun s=>r*e*F (c+r*s)) := by
    funext s
    by_cases hs:s∈localizedProjection K β hβ
    · unfold localizedEndpointTrace
      rw [indicator_of_mem hs,mul_pow,Real.sq_sqrt (mul_nonneg hr.le he.le)]
      unfold F
      rw [indicator_of_mem (show c+r*s∈Ioo (0:ℝ) 1 from hs)]
      rfl
    · unfold localizedEndpointTrace
      rw [indicator_of_notMem hs,zero_pow (by norm_num : (2:ℕ)≠0)]
      unfold F
      rw [indicator_of_notMem (show c+r*s∉Ioo (0:ℝ) 1 from hs),mul_zero]
  rw [hEq,integral_const_mul,affine_forward_integral hF c r hr,integral_indicator measurableSet_Ioo]
  field_simp [hr.ne']
  <;> ring
theorem localized_trace_endpoints_bound (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) (u:H1 (alignedRobinRegion K)) :
    (∫ s,(localizedEndpointTrace K β hβ u 0 s)^2)+(∫ s,(localizedEndpointTrace K β hβ u 1 s)^2)≤
      alignedThickness K*‖H1Trace (alignedRobinCentered K) u‖^2 := by
  rw [localized_trace_endpoint_sq K hβ u 0,localized_trace_endpoint_sq K hβ u 1,←mul_add]
  let f (z:Point 2):=(H1Trace (alignedRobinCentered K) u z)^2
  have hF:Measurable f:=(Lp.stronglyMeasurable (H1Trace (alignedRobinCentered K) u)).measurable.pow_const 2
  have hI:Integrable f (alignedSurface K):=(Lp.memLp (H1Trace (alignedRobinCentered K) u)).integrable_sq
  change alignedThickness K*((∫ x in Ioo (0:ℝ) 1,f (alignedFloorMap K x))+(∫ x in Ioo (0:ℝ) 1,f (alignedRoofMap K x)))≤_
  rw [add_comm,←aligned_projected_surface_readout K hF hI]
  apply mul_le_mul_of_nonneg_left _ (aligned_thickness_spec K).2.1.le
  rw [EndoConnected.endo_Lp_norm_sq]
  have hP:Integrable (fun z=>|alignedNy K z| * f z) (alignedSurface K):=
    hI.bdd_mul' (continuous_abs.measurable.comp (aligned_Ny_measurable K)).aestronglyMeasurable
      (by filter_upwards [aligned_Ny_abs_le K] with z hz;simpa only [Real.norm_eq_abs,abs_abs] using hz)
  exact integral_mono_ae hP hI (by filter_upwards [aligned_Ny_abs_le K] with z hz;exact mul_le_of_le_one_left (sq_nonneg _) hz)
#print axioms affine_forward_integral
#print axioms localized_endpoint_trace_measurable
#print axioms localized_trace_endpoint_sq
#print axioms localized_trace_endpoints_bound
end RobinFull
