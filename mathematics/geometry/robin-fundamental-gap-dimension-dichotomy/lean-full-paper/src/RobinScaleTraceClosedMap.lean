import RobinScaleTraceClosed
import RobinScaleGraphMap
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem scale_trace_map (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) (u : H1 K.region) :
    H1Trace (scaledCentered K a ha) (scaleH1 K.region a ha u)=scaleTracePull K a ha hd (H1Trace K u) := by
  let D := scaledCentered K a ha
  let v : H1TraceGraph K := (traceGraphEquiv K).symm u
  let w : H1TraceGraph D := scaleTraceClosed K a ha hd v
  have hv : tracePhysical K v.val=u.val := trace_graph_inverse_val K u
  have hw : traceGraphEquiv D w=scaleH1 K.region a ha u := by
    apply Subtype.ext
    exact (trace_graph_equiv_val D w).trans ((scale_trace_graph_bulk K a ha hd v.val).trans
      (congrArg (scaleBulkGraph K.region a ha) hv))
  exact (congrArg (H1Trace D) hw.symm).trans ((trace_graph_equiv_trace D w).trans (scale_trace_graph_surface K a ha hd v.val))
#print axioms scale_trace_map
end RobinFull
