import RobinAlignedRemainderContraction
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 950000
def alignedBulkRemainder (K : DiameterAlignedBody) (β : ℝ) (f : Point 2→ℝ) (z : Point 2) :=
  alignedFiberRemainder K β f (euclideanCoordinates z)
theorem aligned_bulk_remainder_measurable (K : DiameterAlignedBody) (β : ℝ) {f : Point 2→ℝ} (hf : Measurable f) :
    Measurable (alignedBulkRemainder K β f):=
  (aligned_fiber_remainder_measurable K β hf).comp euclideanCoordinates.measurable
theorem aligned_bulk_remainder_memLp (K : DiameterAlignedBody) (β : ℝ) {f : Point 2→ℝ}
    (hm : Measurable f) (hf : MemLp f 2 (BulkMeasure (alignedRobinRegion K).carrier)) :
    MemLp (alignedBulkRemainder K β f) 2 (BulkMeasure (alignedRobinRegion K).carrier) := by
  let J:=alignedRobinRegion K
  let R:=alignedBulkRemainder K β f
  let F:=planarZeroFunc J (fun z=>R z^2)
  have hMeas : Measurable F:=
    (((aligned_bulk_remainder_measurable K β hm).pow_const 2).indicator J.open_carrier.measurableSet).comp euclideanCoordinates.symm.measurable
  have he (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) : (fun y=>F (x,y))=
      (Ioo (K.floor x) (K.roof x)).indicator (fun y=>(alignedFiberRemainder K β f (x,y))^2) := by
    funext y
    change J.carrier.indicator (fun z=>R z^2) (planeCart x y)=_
    by_cases hy : y∈Ioo (K.floor x) (K.roof x)
    · rw [indicator_of_mem (aligned_planar_mem.2 ⟨hx,hy⟩),indicator_of_mem hy]
      rfl
    · rw [indicator_of_notMem (fun h=>hy (aligned_planar_mem.1 h).2),indicator_of_notMem hy]
  have he0 (x : ℝ) (hx : x∉Ioo (0:ℝ) 1) : (fun y=>F (x,y))=0 := by
    funext y
    change J.carrier.indicator (fun z=>R z^2) (planeCart x y)=0
    exact indicator_of_notMem (fun h=>hx (aligned_planar_mem.1 h).1) _
  have hAE := (ae_restrict_iff' measurableSet_Ioo).mp (aligned_l2_fiber_ae K hm hf)
  have hProd : Integrable F ((volume:Measure ℝ).prod volume) := by
    apply (integrable_prod_iff hMeas.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hAE] with x hF
      by_cases hx : x∈Ioo (0:ℝ) 1
      · rw [he x hx,integrable_indicator_iff measurableSet_Ioo]
        exact (aligned_fiber_remainder_memLp_at K β hx (hF hx)).integrable_sq
      · rw [he0 x hx]; exact integrable_zero _ _ _
    · have hI := (integrable_indicator_iff measurableSet_Ioo).mpr (aligned_remainder_mass_integrable K β hm hf)
      apply hI.congr
      filter_upwards with x
      by_cases hx : x∈Ioo (0:ℝ) 1
      · rw [indicator_of_mem hx]
        have hN : (fun y=>‖F (x,y)‖)=fun y=>F (x,y) := by
          funext y
          rw [Real.norm_eq_abs,abs_of_nonneg]
          change 0≤J.carrier.indicator (fun z=>R z^2) (planeCart x y)
          exact indicator_nonneg (fun _ _=>sq_nonneg _) _
        rw [hN,he x hx,integral_indicator measurableSet_Ioo]
        simp [alignedRemainderMass,alignedFloorExt,alignedRoofExt,Set.piecewise,hx]
      · rw [indicator_of_notMem hx]
        have hN : (fun y=>‖F (x,y)‖)=0 := by
          funext y
          have H:=congrFun (he0 x hx) y
          simp [H]
        rw [hN]; exact (integral_zero _ _).symm
  have hProd' : Integrable F (volume:Measure (ℝ×ℝ)) := hProd
  have hInd : Integrable (J.carrier.indicator (fun z=>R z^2)) volume :=
    ((euclideanCoordinates_volumePreserving.symm euclideanCoordinates).integrable_comp_emb
      euclideanCoordinates.symm.measurableEmbedding).mp hProd'
  exact (memLp_two_iff_integrable_sq ((aligned_bulk_remainder_measurable K β hm).aestronglyMeasurable)).mpr
    ((integrable_indicator_iff J.open_carrier.measurableSet).mp hInd)
theorem aligned_bulk_remainder_mass_contract (K : DiameterAlignedBody) (β : ℝ) {f : Point 2→ℝ}
    (hm : Measurable f) (hf : MemLp f 2 (BulkMeasure (alignedRobinRegion K).carrier)) :
    (∫ z,(alignedBulkRemainder K β f z)^2 ∂BulkMeasure (alignedRobinRegion K).carrier)≤
      ∫ z,f z^2 ∂BulkMeasure (alignedRobinRegion K).carrier := by
  rw [aligned_bulk_fubini K (aligned_bulk_remainder_memLp K β hm hf).integrable_sq]
  have H : (∫ x in Ioo (0:ℝ) 1,∫ y in Ioo (K.floor x) (K.roof x),(alignedBulkRemainder K β f (planeCart x y))^2)=
      ∫ x in Ioo (0:ℝ) 1,alignedRemainderMass K β f x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp [alignedRemainderMass,alignedFloorExt,alignedRoofExt,Set.piecewise,hx,alignedBulkRemainder,show ∀ y : ℝ,euclideanCoordinates (planeCart x y)=(x,y) from fun _=>rfl]
  rw [H]
  exact aligned_remainder_mass_contract K β hm hf
#print axioms aligned_bulk_remainder_measurable
#print axioms aligned_bulk_remainder_memLp
#print axioms aligned_bulk_remainder_mass_contract
end RobinFull
