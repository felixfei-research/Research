import RobinScaleBulkMass
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem scale_graph_partial_sq (K : Region dim) (a : ℝ) (ha : 0<a) (u : BulkGraph K.carrier) (i : Fin dim) :
    ‖partialMap (scaledRegion K a ha).carrier i (scaleBulkGraph K a ha u)‖^2 =
      (a^dim*a⁻¹^2)*‖partialMap K.carrier i u‖^2 := by
  have h := scale_graph_partial_map K a ha u i
  have e := congrArg (fun v : BulkL2 (scaledRegion K a ha).carrier=>‖v‖^2) h
  refine e.trans ?_
  change ‖a⁻¹ • scaleBulkPull K a ha (partialMap K.carrier i u)‖^2=_ 
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ha.le),mul_pow]
  rw [scale_bulk_pull_norm_sq K a ha (partialMap K.carrier i u)]
  ring
#print axioms scale_graph_partial_sq
end RobinFull
