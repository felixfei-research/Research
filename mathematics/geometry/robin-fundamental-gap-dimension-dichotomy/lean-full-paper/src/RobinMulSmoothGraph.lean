import RobinMulSmoothMass
import RobinMulSmoothPartial
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 600000
theorem mul_smooth_graph (K : Region dim) (m : SmoothMultiplier dim) {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    mulBulkGraph K m (regionJet K f hf)=regionJet K (fun z=>m.f z*f z) (m.diff.mul hf) :=
  bulkGraph_ext (Ω:=K.carrier)
    (u:=mulBulkGraph K m (regionJet K f hf))
    (v:=regionJet K (fun z=>m.f z*f z) (m.diff.mul hf))
    ((mul_bulk_mass_map K m (regionJet K f hf)).trans (mul_smooth_mass_map K m hf))
    (fun i=>(mul_bulk_partial_map K m (regionJet K f hf) i).trans (mul_smooth_partial_map K m hf i))
#print axioms mul_smooth_graph
end RobinFull
