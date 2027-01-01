import RobinScaleTraceGraphDef
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000
theorem scale_trace_graph_bulk (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) (u : TraceGraph K) :
    tracePhysical (scaledCentered K a ha) (scaleTraceGraph K a ha hd u)=
      scaleBulkGraph K.region a ha (tracePhysical K u) := rfl
theorem scale_trace_graph_surface (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) (u : TraceGraph K) :
    traceValueMap (scaledCentered K a ha) (scaleTraceGraph K a ha hd u)=
      scaleTracePull K a ha hd (traceValueMap K u) := rfl
#print axioms scale_trace_graph_bulk
#print axioms scale_trace_graph_surface
end RobinFull
