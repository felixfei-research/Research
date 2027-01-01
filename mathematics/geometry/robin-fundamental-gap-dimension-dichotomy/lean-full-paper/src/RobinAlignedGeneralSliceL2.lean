import RobinAlignedFiberIntegrated
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 850000
theorem aligned_l2_fiber_ae (K : DiameterAlignedBody) {f : Point 2→ℝ}
    (hm : Measurable f) (hf : MemLp f 2 (BulkMeasure (alignedRobinRegion K).carrier)) :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) 1),MemLp (fun y=>f (planeCart x y)) 2
      (volume.restrict (Ioo (K.floor x) (K.roof x))) := by
  have hF:=planar_zero_func_integrable (alignedRobinRegion K) hf.integrable_sq
  have H:=ae_restrict_of_ae (s:=Ioo (0:ℝ) 1) hF.prod_right_ae
  filter_upwards [H,ae_restrict_mem measurableSet_Ioo] with x hI hx
  have he : (fun y=>planarZeroFunc (alignedRobinRegion K) (fun z=>f z^2) (x,y))=
      (Ioo (K.floor x) (K.roof x)).indicator (fun y=>f (planeCart x y)^2) := by
    funext y
    unfold planarZeroFunc
    change (alignedRobinRegion K).carrier.indicator (fun z=>f z^2) (planeCart x y)=_
    by_cases hy : y∈Ioo (K.floor x) (K.roof x)
    · rw [indicator_of_mem (aligned_planar_mem.2 ⟨hx,hy⟩),indicator_of_mem hy]
    · rw [indicator_of_notMem (fun h=>hy (aligned_planar_mem.1 h).2),indicator_of_notMem hy]
  rw [he,integrable_indicator_iff measurableSet_Ioo] at hI
  have hM : AEStronglyMeasurable (fun y=>f (planeCart x y)) (volume.restrict (Ioo (K.floor x) (K.roof x))) := by
    exact (hm.comp (continuous_planeCart_y x).measurable).aestronglyMeasurable
  exact (memLp_two_iff_integrable_sq hM).mpr hI
#print axioms aligned_l2_fiber_ae
end RobinFull
