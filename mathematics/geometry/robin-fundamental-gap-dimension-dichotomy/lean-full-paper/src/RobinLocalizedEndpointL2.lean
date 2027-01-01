import RobinLocalizedEndpointTrace
import RobinAnisotropicMeasure
import RobinLocalizedTraceEnergy
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1500000
theorem localized_endpoint_memLp (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) (u:H1 (alignedRobinRegion K)) (i:Fin 2):
    MemLp (localizedEndpointTrace K β hβ u i) 2 volume := by
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  let c:=localizedCenter K β hβ
  let f:=H1Trace (alignedRobinCentered K) u
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have hM:Measurable f:=(Lp.stronglyMeasurable f).measurable
  have hI:MemLp f 2 (Measure.map (endpointMap K i) (volume.restrict (Ioo (0:ℝ) 1))):=by
    apply (Lp.memLp f).mono_measure
    fin_cases i
    · change alignedFloorProjected K≤alignedSurface K
      exact (Measure.le_add_left le_rfl).trans (aligned_projected_le_surface K)
    · change alignedRoofProjected K≤alignedSurface K
      exact (Measure.le_add_right le_rfl).trans (aligned_projected_le_surface K)
  have hQ:MemLp (fun x=>f (endpointMap K i x)) 2 (volume.restrict (Ioo (0:ℝ) 1)):=by
    exact hI.comp_of_map (endpoint_map_measurable K i).aemeasurable
  let F:ℝ→ℝ:=(Ioo (0:ℝ) 1).indicator (fun x=>f (endpointMap K i x))
  have hF:MemLp F 2 volume:=(memLp_indicator_iff_restrict measurableSet_Ioo).2 hQ
  have hL:MemLp F 2 (ENNReal.ofReal r⁻¹ • (volume:Measure ℝ)):=hF.smul_measure (by simp)
  have hA:(Measure.map (fun s:ℝ=>c+r*s) volume)=(ENNReal.ofReal r⁻¹ • (volume:Measure ℝ)):=anisotropic_axis_map c r hr
  rw [←hA] at hL
  have hL':MemLp (fun s=>F (c+r*s)) 2 volume:=hL.comp_of_map (continuous_const.add (continuous_const.mul continuous_id)).measurable.aemeasurable
  apply (hL'.const_mul (Real.sqrt (r*e))).ae_eq
  exact ae_of_all _ fun s=>by
    change Real.sqrt (r*e)*F (c+r*s)=localizedEndpointTrace K β hβ u i s
    by_cases hS:s∈localizedProjection K β hβ
    · have hX:c+r*s∈Ioo (0:ℝ) 1:=hS
      simp [F,localizedEndpointTrace,hS,hX,localizedAxial,c,r,f,e]
    · have hX:c+r*s∉Ioo (0:ℝ) 1:=hS
      simp [F,localizedEndpointTrace,hS,hX]
theorem localized_endpoint_pair_norm (K:DiameterAlignedBody) {β:ℝ} (hβ:0<β) (u:H1 (alignedRobinRegion K)) :
    let T:=fun i:Fin 2=>(localized_endpoint_memLp K hβ u i).toLp (localizedEndpointTrace K β hβ u i)
    ‖T 0‖^2+‖T 1‖^2≤alignedThickness K*‖H1Trace (alignedRobinCentered K) u‖^2 := by
  dsimp only
  have H:=localized_trace_endpoints_bound K hβ u
  simp_rw [EndoConnected.endo_Lp_norm_sq]
  have hE (i:Fin 2):(∫ s,((localized_endpoint_memLp K hβ u i).toLp (localizedEndpointTrace K β hβ u i) s)^2)=
      ∫ s,(localizedEndpointTrace K β hβ u i s)^2:=by
    apply integral_congr_ae
    filter_upwards [(localized_endpoint_memLp K hβ u i).coeFn_toLp] with s hs
    rw [hs]
  rw [hE,hE]
  simpa only [EndoConnected.endo_Lp_norm_sq] using H
#print axioms localized_endpoint_memLp
#print axioms localized_endpoint_pair_norm
end RobinFull
