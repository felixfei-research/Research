import RobinTraceGraphReadout
import RobinBulkMultiplier
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000
def mulTraceValue (K : CenteredRegion dim) (m : SmoothMultiplier dim) :
    TraceL2 K→L[ℝ] TraceL2 K :=
  robinMulCLM _ m.f m.diff.continuous.aestronglyMeasurable m.C m.nonneg (Eventually.of_forall m.bound)
def mulTraceGraph (K : CenteredRegion dim) (m : SmoothMultiplier dim) :
    TraceGraph K→L[ℝ] TraceGraph K :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    (((mulBulkGraph K.region m).comp (tracePhysical K)).prod
      ((mulTraceValue K m).comp (traceValueMap K)))

theorem mul_trace_graph_bulk (K : CenteredRegion dim) (m : SmoothMultiplier dim) (u : TraceGraph K) :
    tracePhysical K (mulTraceGraph K m u)=mulBulkGraph K.region m (tracePhysical K u) := rfl
theorem mul_trace_graph_surface (K : CenteredRegion dim) (m : SmoothMultiplier dim) (u : TraceGraph K) :
    traceValueMap K (mulTraceGraph K m u)=mulTraceValue K m (traceValueMap K u) := rfl
#print axioms mul_trace_graph_bulk
#print axioms mul_trace_graph_surface
end RobinFull
