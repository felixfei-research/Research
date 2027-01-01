import RobinScalePullNorm
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem scale_graph_mass_sq (K : Region dim) (a : ℝ) (ha : 0<a) (u : BulkGraph K.carrier) :
    ‖massMap (scaledRegion K a ha).carrier (scaleBulkGraph K a ha u)‖^2 =
      a^dim*‖massMap K.carrier u‖^2 :=
  (congrArg (fun v : BulkL2 (scaledRegion K a ha).carrier=>‖v‖^2)
    (scale_graph_mass_map K a ha u)).trans (scale_bulk_pull_norm_sq K a ha (massMap K.carrier u))
#print axioms scale_graph_mass_sq
end RobinFull
