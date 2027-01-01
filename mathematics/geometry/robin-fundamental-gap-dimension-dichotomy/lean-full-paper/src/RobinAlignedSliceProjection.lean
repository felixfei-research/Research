import RobinAlignedSliceMeasurable
import RobinSliceEnergySlope
noncomputable section
open Set Filter MeasureTheory Real
open scoped NNReal ENNReal Topology Interval ContDiff
namespace RobinFull
open SharpSteklov RobinInterval
set_option maxHeartbeats 900000
def alignedFiberMode (K : DiameterAlignedBody) (β : ℝ) (p : ℝ×ℝ) : ℝ :=
    sliceShiftMode (alignedFloorExt K p.1) (alignedRoofExt K p.1) β p.2
def alignedFiberCoeff (K : DiameterAlignedBody) (β : ℝ) (f : Point 2→ℝ) (x : ℝ) : ℝ :=
    (∫ y in Ioo (alignedFloorExt K x) (alignedRoofExt K x),f (planeCart x y)*alignedFiberMode K β (x,y)) /
      (∫ y in Ioo (alignedFloorExt K x) (alignedRoofExt K x),(alignedFiberMode K β (x,y))^2)
def alignedFiberRemainder (K : DiameterAlignedBody) (β : ℝ) (f : Point 2→ℝ) (p : ℝ×ℝ) : ℝ :=
    f (planeCart p.1 p.2)-alignedFiberCoeff K β f p.1*alignedFiberMode K β p
def alignedFiberGround (K : DiameterAlignedBody) (β : ℝ) (x : ℝ) : ℝ :=
    sliceGroundEnergy (alignedFloorExt K x) (alignedRoofExt K x) β
def alignedFiberGap (K : DiameterAlignedBody) (β : ℝ) (x : ℝ) : ℝ :=
    sliceGapEnergy (alignedFloorExt K x) (alignedRoofExt K x) β
theorem aligned_fiber_mode_measurable (K : DiameterAlignedBody) (β : ℝ) : Measurable (alignedFiberMode K β) :=
  measurable_slice_shift_mode ((aligned_floor_measurable K).comp measurable_fst)
    ((aligned_roof_measurable K).comp measurable_fst) measurable_snd β
theorem aligned_fiber_coeff_measurable (K : DiameterAlignedBody) (β : ℝ) {f : Point 2→ℝ} (hf : Measurable f) :
    Measurable (alignedFiberCoeff K β f) := by
  unfold alignedFiberCoeff
  exact (measurable_slice_integral (aligned_floor_measurable K) (aligned_roof_measurable K)
    ((hf.comp euclideanCoordinates.symm.measurable).mul (aligned_fiber_mode_measurable K β))).div
    (measurable_slice_integral (aligned_floor_measurable K) (aligned_roof_measurable K)
      ((aligned_fiber_mode_measurable K β).pow_const 2))
theorem aligned_fiber_remainder_measurable (K : DiameterAlignedBody) (β : ℝ) {f : Point 2→ℝ} (hf : Measurable f) :
    Measurable (alignedFiberRemainder K β f) :=
  (hf.comp euclideanCoordinates.symm.measurable).sub
    (((aligned_fiber_coeff_measurable K β hf).comp measurable_fst).mul (aligned_fiber_mode_measurable K β))
theorem aligned_fiber_ground_measurable (K : DiameterAlignedBody) (β : ℝ) : Measurable (alignedFiberGround K β) :=
  measurable_slice_ground (aligned_floor_measurable K) (aligned_roof_measurable K) β
theorem aligned_fiber_gap_measurable (K : DiameterAlignedBody) (β : ℝ) : Measurable (alignedFiberGap K β) :=
  measurable_slice_gap (aligned_floor_measurable K) (aligned_roof_measurable K) β
theorem aligned_fiber_coeff_eq (K : DiameterAlignedBody) (β : ℝ) (f : Point 2→ℝ) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    alignedFiberCoeff K β f x=sliceShiftCoeff (K.floor x) (K.roof x) β (fun y=>f (planeCart x y)) := by
  unfold alignedFiberCoeff alignedFiberMode sliceShiftCoeff sliceInner sliceMass
  simp only [alignedFloorExt,alignedRoofExt,Set.piecewise,hx,if_true]
  rw [intervalIntegral.integral_of_le (aligned_width_positive K hx).le,
    intervalIntegral.integral_of_le (aligned_width_positive K hx).le]
  simp only [integral_Ioc_eq_integral_Ioo]
theorem aligned_fiber_pointwise_lower (K : DiameterAlignedBody) {β : ℝ} (hβ : 0≤β) {f : Point 2→ℝ} (hf : ContDiff ℝ 1 f)
    {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) :
    alignedFiberGround K β x*(∫ y in Ioo (K.floor x) (K.roof x),(f (planeCart x y))^2)+
    alignedFiberGap K β x*(∫ y in Ioo (K.floor x) (K.roof x),(alignedFiberRemainder K β f (x,y))^2)≤
      (∫ y in Ioo (K.floor x) (K.roof x),(lineDeriv ℝ f (planeCart x y) (planeCart 0 1))^2)+
        β*((f (alignedRoofMap K x))^2+(f (alignedFloorMap K x))^2) := by
  have hl:=aligned_width_positive K hx
  have H:=slice_shift_lower hl hβ (fun y=>f (planeCart x y)) (aligned_slice_smooth f hf x)
  unfold sliceRobinForm sliceMass at H
  simp only [intervalIntegral.integral_of_le hl.le,integral_Ioc_eq_integral_Ioo,aligned_slice_deriv f hf x] at H
  unfold alignedFiberGround alignedFiberGap alignedFiberRemainder alignedFiberMode alignedRoofMap alignedFloorMap
  simp only [Prod.fst,Prod.snd]

  rw [aligned_fiber_coeff_eq K β f hx]
  simp only [alignedFloorExt,alignedRoofExt,Set.piecewise,hx,if_true]
  linarith
#print axioms aligned_fiber_mode_measurable
#print axioms aligned_fiber_coeff_measurable
#print axioms aligned_fiber_remainder_measurable
#print axioms aligned_fiber_ground_measurable
#print axioms aligned_fiber_gap_measurable
#print axioms aligned_fiber_coeff_eq
#print axioms aligned_fiber_pointwise_lower
end RobinFull
