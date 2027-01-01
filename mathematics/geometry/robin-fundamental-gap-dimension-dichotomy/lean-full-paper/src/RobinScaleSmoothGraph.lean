import RobinScaleGraphOperators
import RobinScaleSmoothMassMap
import RobinScaleSmoothPartialMap
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000

theorem scale_graph_smooth (K : Region dim) (a : ℝ) (ha : 0<a) {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    scaleBulkGraph K a ha (regionJet K f hf) =
      regionJet (scaledRegion K a ha) (scaleSmoothFun a f) (scale_smooth_contDiff a hf) := by
  exact bulkGraph_ext (Ω:=(scaledRegion K a ha).carrier)
    (u:=scaleBulkGraph K a ha (regionJet K f hf))
    (v:=regionJet (scaledRegion K a ha) (scaleSmoothFun a f) (scale_smooth_contDiff a hf))
    ((scale_graph_mass_map K a ha (regionJet K f hf)).trans (scale_smooth_mass_map K a ha hf))
    (fun i=>(scale_graph_partial_map K a ha (regionJet K f hf) i).trans (scale_smooth_partial_map K a ha hf i))

#print axioms scale_graph_smooth
end RobinFull
