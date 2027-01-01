import RobinAlignedGeneralSliceL2
import RobinRealL2Projection
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology Interval
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 950000
theorem aligned_fiber_mode_memLp (K : DiameterAlignedBody) (β : ℝ) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    MemLp (fun y=>alignedFiberMode K β (x,y)) 2 (volume.restrict (Ioo (K.floor x) (K.roof x))) := by
  apply MemLp.of_bound ((aligned_fiber_mode_measurable K β).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
  apply ae_of_all
  intro y
  unfold alignedFiberMode sliceShiftMode sliceCosMode
  simp [Real.norm_eq_abs,Real.abs_cos_le_one]
theorem aligned_fiber_mode_mass_positive (K : DiameterAlignedBody) (β : ℝ) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    0<∫ y in Ioo (K.floor x) (K.roof x),(alignedFiberMode K β (x,y))^2 := by
  have H:=slice_shift_mode_mass_pos (β:=β) (aligned_width_positive K hx)
  unfold sliceMass at H
  rw [intervalIntegral.integral_of_le (aligned_width_positive K hx).le,integral_Ioc_eq_integral_Ioo] at H
  simpa [alignedFiberMode,alignedFloorExt,alignedRoofExt,Set.piecewise,hx] using H
theorem aligned_fiber_remainder_memLp_at (K : DiameterAlignedBody) (β : ℝ) {f : Point 2→ℝ}
    {x : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (hf : MemLp (fun y=>f (planeCart x y)) 2 (volume.restrict (Ioo (K.floor x) (K.roof x)))) :
    MemLp (fun y=>alignedFiberRemainder K β f (x,y)) 2 (volume.restrict (Ioo (K.floor x) (K.roof x))) := by
  exact hf.sub ((aligned_fiber_mode_memLp K β hx).const_mul (alignedFiberCoeff K β f x))
theorem aligned_fiber_remainder_mass_le (K : DiameterAlignedBody) (β : ℝ) {f : Point 2→ℝ}
    {x : ℝ} (hx : x∈Ioo (0:ℝ) 1)
    (hf : MemLp (fun y=>f (planeCart x y)) 2 (volume.restrict (Ioo (K.floor x) (K.roof x)))) :
    (∫ y in Ioo (K.floor x) (K.roof x),(alignedFiberRemainder K β f (x,y))^2)≤
      ∫ y in Ioo (K.floor x) (K.roof x),(f (planeCart x y))^2 := by
  have H:=real_l2_remainder_contract hf (aligned_fiber_mode_memLp K β hx) (aligned_fiber_mode_mass_positive K β hx)
  unfold alignedFiberRemainder alignedFiberCoeff
  simp only [Prod.fst,Prod.snd,alignedFloorExt,alignedRoofExt,Set.piecewise,hx,if_true]
  exact H
def alignedRemainderMass (K : DiameterAlignedBody) (β : ℝ) (f : Point 2→ℝ) (x : ℝ) :=
  ∫ y in Ioo (alignedFloorExt K x) (alignedRoofExt K x),(alignedFiberRemainder K β f (x,y))^2
theorem aligned_remainder_mass_integrable (K : DiameterAlignedBody) (β : ℝ) {f : Point 2→ℝ}
    (hm : Measurable f) (hf : MemLp f 2 (BulkMeasure (alignedRobinRegion K).carrier)) :
    Integrable (alignedRemainderMass K β f) (volume.restrict (Ioo (0:ℝ) 1)) := by
  have hB:=aligned_slice_integrability K hf.integrable_sq
  have hM : Measurable (alignedRemainderMass K β f) :=
    measurable_slice_integral (aligned_floor_measurable K) (aligned_roof_measurable K)
      ((aligned_fiber_remainder_measurable K β hm).pow_const 2)
  apply hB.mono' hM.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo,aligned_l2_fiber_ae K hm hf] with x hx hF
  unfold alignedRemainderMass

  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>sq_nonneg _))]
  simpa [alignedRemainderMass,alignedFloorExt,alignedRoofExt,Set.piecewise,hx] using aligned_fiber_remainder_mass_le K β hx hF
theorem aligned_remainder_mass_contract (K : DiameterAlignedBody) (β : ℝ) {f : Point 2→ℝ}
    (hm : Measurable f) (hf : MemLp f 2 (BulkMeasure (alignedRobinRegion K).carrier)) :
    (∫ x in Ioo (0:ℝ) 1,alignedRemainderMass K β f x)≤
      ∫ z,f z^2 ∂BulkMeasure (alignedRobinRegion K).carrier := by
  rw [aligned_bulk_fubini K hf.integrable_sq]
  apply integral_mono_ae (aligned_remainder_mass_integrable K β hm hf) (aligned_slice_integrability K hf.integrable_sq)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,aligned_l2_fiber_ae K hm hf] with x hx hF
  simpa [alignedRemainderMass,alignedFloorExt,alignedRoofExt,Set.piecewise,hx] using aligned_fiber_remainder_mass_le K β hx hF
#print axioms aligned_fiber_mode_memLp
#print axioms aligned_fiber_mode_mass_positive
#print axioms aligned_fiber_remainder_memLp_at
#print axioms aligned_fiber_remainder_mass_le
#print axioms aligned_remainder_mass_integrable
#print axioms aligned_remainder_mass_contract
end RobinFull
