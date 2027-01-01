import RobinAlignedFloorDensity
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 850000
theorem aligned_frontier_graph_cover (K : DiameterAlignedBody) {z : Point 2}
    (hz : z∈frontier (alignedRobinRegion K).carrier) (hx : euclideanX z∈Ioo (0:ℝ) 1) :
    z∈alignedRoofSet K∪alignedFloorSet K := by
  have hz' : z∈frontier K.carrier := by
    rw [frontier,aligned_robin_closure,(alignedRobinRegion K).open_carrier.interior_eq] at hz
    rw [frontier,K.compact.isClosed.closure_eq]
    exact hz
  have H : planeCart (euclideanX z) (euclideanY z)∈frontier K.carrier := by simpa only [planeCart_reconstruct] using hz'
  have hG := (K.actual_frontier_vertical_iff hx).mp H
  rcases hG with hG|hG
  · left
    exact ⟨hx,by simpa [alignedRoofExt,Set.piecewise,hx] using hG⟩
  · right
    exact ⟨hx,by simpa [alignedFloorExt,Set.piecewise,hx] using hG⟩
theorem aligned_roof_surface_integral (K : DiameterAlignedBody) {f : Point 2→ℝ} (hf : Measurable f) :
    (∫ z in alignedRoofSet K,f z ∂alignedSurface K)=
      ∫ x in Ioo (0:ℝ) 1,Real.sqrt (1+(deriv K.roof x)^2)*f (alignedRoofMap K x) := by
  change (∫ z,f z ∂(alignedSurface K).restrict (alignedRoofSet K))=_
  rw [aligned_roof_surface_eq_weight]
  have hm : Measurable (fun z=>ENNReal.ofReal (alignedRoofWeight K z)):=ENNReal.measurable_ofReal.comp (aligned_roof_weight_measurable K)
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul]
  have he (z : Point 2) : (ENNReal.ofReal (alignedRoofWeight K z)).toReal=alignedRoofWeight K z := ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  simp_rw [he]
  unfold alignedRoofProjected
  rw [integral_map (aligned_roof_map_measurable K).aemeasurable ((aligned_roof_weight_measurable K).mul hf).aestronglyMeasurable]
  rfl
theorem aligned_floor_surface_integral (K : DiameterAlignedBody) {f : Point 2→ℝ} (hf : Measurable f) :
    (∫ z in alignedFloorSet K,f z ∂alignedSurface K)=
      ∫ x in Ioo (0:ℝ) 1,Real.sqrt (1+(deriv K.floor x)^2)*f (alignedFloorMap K x) := by
  change (∫ z,f z ∂(alignedSurface K).restrict (alignedFloorSet K))=_
  rw [aligned_floor_surface_eq_weight]
  have hm : Measurable (fun z=>ENNReal.ofReal (alignedFloorWeight K z)):=ENNReal.measurable_ofReal.comp (aligned_floor_weight_measurable K)
  rw [integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [smul_eq_mul]
  have he (z : Point 2) : (ENNReal.ofReal (alignedFloorWeight K z)).toReal=alignedFloorWeight K z := ENNReal.toReal_ofReal (Real.sqrt_nonneg _)
  simp_rw [he]
  unfold alignedFloorProjected
  rw [integral_map (aligned_floor_map_measurable K).aemeasurable ((aligned_floor_weight_measurable K).mul hf).aestronglyMeasurable]
  rfl
theorem aligned_surface_coarea_local (K : DiameterAlignedBody) {f : Point 2→ℝ}
    (hf : Measurable f) (hI : Integrable f (alignedSurface K))
    (hZ : ∀ z,euclideanX z∉Ioo (0:ℝ) 1→f z=0) :
    (∫ z,f z ∂alignedSurface K)=
      (∫ x in Ioo (0:ℝ) 1,Real.sqrt (1+(deriv K.roof x)^2)*f (alignedRoofMap K x))+
      ∫ x in Ioo (0:ℝ) 1,Real.sqrt (1+(deriv K.floor x)^2)*f (alignedFloorMap K x) := by
  have hm : MeasurableSet (alignedRoofSet K∪alignedFloorSet K) :=
    (aligned_roof_set_measurable K).union (aligned_floor_set_measurable K)
  have H : (∫ z,f z ∂alignedSurface K)=∫ z in alignedRoofSet K∪alignedFloorSet K,f z ∂alignedSurface K := by
    rw [←integral_indicator hm]
    apply integral_congr_ae
    filter_upwards [radial_surface_supported (alignedRobinCentered K)] with z hz
    by_cases hX : euclideanX z∈Ioo (0:ℝ) 1
    · rw [indicator_of_mem (aligned_frontier_graph_cover K hz hX)]
    · by_cases h : z∈alignedRoofSet K∪alignedFloorSet K
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h,hZ z hX]
  rw [H]
  change (∫ z,f z ∂(alignedSurface K).restrict (alignedRoofSet K∪alignedFloorSet K))=_
  rw [Measure.restrict_union (aligned_roof_floor_disjoint K) (aligned_floor_set_measurable K),
    integral_add_measure hI.integrableOn hI.integrableOn,aligned_roof_surface_integral K hf,aligned_floor_surface_integral K hf]
#print axioms aligned_frontier_graph_cover
#print axioms aligned_roof_surface_integral
#print axioms aligned_floor_surface_integral
#print axioms aligned_surface_coarea_local
end RobinFull
