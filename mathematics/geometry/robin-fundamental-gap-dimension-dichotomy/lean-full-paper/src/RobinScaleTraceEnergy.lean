import RobinScaleTraceClosedMap
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000
theorem scale_trace_sq (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) (u : H1 K.region) :
    ‖H1Trace (scaledCentered K a ha) (scaleH1 K.region a ha u)‖^2=a^(dim-1)*‖H1Trace K u‖^2 :=
  (congrArg (fun v : TraceL2 (scaledCentered K a ha)=>‖v‖^2)
    (scale_trace_map K a ha hd u)).trans (scale_trace_pull_sq K a ha hd (H1Trace K u))
#print axioms scale_trace_sq
end RobinFull
