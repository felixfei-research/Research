import RobinPhysicalSurface
import SteklovConvexCellMeasure
import SteklovDiameterBoundary
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 850000
def alignedRobinRegion (K : DiameterAlignedBody) : Region 2 :=
  ⟨interior K.carrier,isOpen_interior,K.compact.isBounded.subset interior_subset,K.convex.interior,K.solid⟩
def alignedRobinCentered (K : DiameterAlignedBody) : CenteredRegion 2 :=
  ⟨alignedRobinRegion K,K.solid.choose,K.solid.choose_spec⟩
theorem aligned_robin_closure (K : DiameterAlignedBody) :
    closure (alignedRobinRegion K).carrier=K.carrier :=
  (K.convex.closure_interior_eq_closure_of_nonempty_interior K.solid).trans K.compact.isClosed.closure_eq
def alignedRoofExt (K : DiameterAlignedBody) : ℝ→ℝ := (Ioo (0:ℝ) 1).piecewise K.roof (fun _=>0)
def alignedFloorExt (K : DiameterAlignedBody) : ℝ→ℝ := (Ioo (0:ℝ) 1).piecewise K.floor (fun _=>0)
theorem aligned_roof_measurable (K : DiameterAlignedBody) : Measurable (alignedRoofExt K) :=
  (show ContinuousOn K.roof (Ioo (0:ℝ) 1) from fun x hx=>(K.roof_continuousAt_central hx).continuousWithinAt).measurable_piecewise
    continuousOn_const measurableSet_Ioo
theorem aligned_floor_measurable (K : DiameterAlignedBody) : Measurable (alignedFloorExt K) :=
  (show ContinuousOn K.floor (Ioo (0:ℝ) 1) from fun x hx=>(K.floor_continuousAt_central hx).continuousWithinAt).measurable_piecewise
    continuousOn_const measurableSet_Ioo
def alignedRoofMap (K : DiameterAlignedBody) (x : ℝ) : Point 2 := planeCart x (alignedRoofExt K x)
def alignedFloorMap (K : DiameterAlignedBody) (x : ℝ) : Point 2 := planeCart x (alignedFloorExt K x)
theorem aligned_roof_map_measurable (K : DiameterAlignedBody) : Measurable (alignedRoofMap K) := by
  unfold alignedRoofMap
  change Measurable (fun x=>euclideanCoordinates.symm (x,alignedRoofExt K x))
  exact euclideanCoordinates.symm.measurable.comp (measurable_id.prodMk (aligned_roof_measurable K))
theorem aligned_floor_map_measurable (K : DiameterAlignedBody) : Measurable (alignedFloorMap K) := by
  unfold alignedFloorMap
  change Measurable (fun x=>euclideanCoordinates.symm (x,alignedFloorExt K x))
  exact euclideanCoordinates.symm.measurable.comp (measurable_id.prodMk (aligned_floor_measurable K))
def alignedRoofSet (K : DiameterAlignedBody) : Set (Point 2) :=
  {z | euclideanX z∈Ioo (0:ℝ) 1 ∧ euclideanY z=alignedRoofExt K (euclideanX z)}
def alignedFloorSet (K : DiameterAlignedBody) : Set (Point 2) :=
  {z | euclideanX z∈Ioo (0:ℝ) 1 ∧ euclideanY z=alignedFloorExt K (euclideanX z)}
theorem aligned_roof_set_measurable (K : DiameterAlignedBody) : MeasurableSet (alignedRoofSet K) :=
  (measurableSet_Ioo.preimage euclideanX_lipschitz.continuous.measurable).inter
    (measurableSet_eq_fun euclideanY_lipschitz.continuous.measurable ((aligned_roof_measurable K).comp euclideanX_lipschitz.continuous.measurable))
theorem aligned_floor_set_measurable (K : DiameterAlignedBody) : MeasurableSet (alignedFloorSet K) :=
  (measurableSet_Ioo.preimage euclideanX_lipschitz.continuous.measurable).inter
    (measurableSet_eq_fun euclideanY_lipschitz.continuous.measurable ((aligned_floor_measurable K).comp euclideanX_lipschitz.continuous.measurable))
theorem aligned_width_positive (K : DiameterAlignedBody) {x : ℝ} (hx : x∈Ioo (0:ℝ) 1) : K.floor x<K.roof x := by
  let e:=min x (1-x)/2
  have he : 0<e:=div_pos (lt_min hx.1 (sub_pos.mpr hx.2)) (by norm_num)
  have hX : x∈Icc e (1-e) := by
    have h1:=min_le_left x (1-x)
    have h2:=min_le_right x (1-x)
    exact ⟨by dsimp [e];linarith [hx.1],by dsimp [e];linarith [hx.2]⟩
  obtain ⟨q,hq,hW,hWmax,hpos,hR,hF⟩:=K.width_trimmed_positive_and_lip e he
  have H:=hpos x hX
  have hWpos : 0<K.width x:=(mul_pos he hW).trans_le H
  unfold DiameterAlignedBody.width at hWpos
  linarith
#print axioms aligned_robin_closure
#print axioms aligned_roof_map_measurable
#print axioms aligned_floor_map_measurable
#print axioms aligned_roof_set_measurable
#print axioms aligned_floor_set_measurable
#print axioms aligned_width_positive
end RobinFull
