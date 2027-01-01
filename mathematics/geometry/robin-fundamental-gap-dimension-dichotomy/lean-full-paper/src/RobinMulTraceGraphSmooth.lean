import RobinMulTraceGraphOps
import RobinMulSmoothLp
import RobinMulSmoothGraph
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000
theorem mul_trace_jet_surface (K : CenteredRegion dim) (m : SmoothMultiplier dim)
    {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    mulTraceValue K m (traceValueMap K (traceJet K f hf))=
      traceValueMap K (traceJet K (fun z=>m.f z*f z) (m.diff.mul hf)) := by
  let g := fun z=>m.f z*f z
  have hg : ContDiff ℝ 1 g := m.diff.mul hf
  have h1 : MemLp f 2 (surfaceMeasure K) := surface_cont_memLp K hf.continuous
  have h2 : MemLp g 2 (surfaceMeasure K) := surface_cont_memLp K hg.continuous
  change mulTraceValue K m (h1.toLp f)=h2.toLp g
  exact robin_mul_toLp _ m.f m.diff.continuous.aestronglyMeasurable m.C m.nonneg
    (Eventually.of_forall m.bound) h1 h2 (ae_of_all _ fun z=>rfl)
theorem mul_trace_jet (K : CenteredRegion dim) (m : SmoothMultiplier dim)
    {f : Point dim→ℝ} (hf : ContDiff ℝ 1 f) :
    mulTraceGraph K m (traceJet K f hf)=traceJet K (fun z=>m.f z*f z) (m.diff.mul hf) :=
  trace_graph_ext K
    ((mul_trace_graph_bulk K m (traceJet K f hf)).trans (mul_smooth_graph K.region m hf))
    ((mul_trace_graph_surface K m (traceJet K f hf)).trans (mul_trace_jet_surface K m hf))
#print axioms mul_trace_jet_surface
#print axioms mul_trace_jet
end RobinFull
