import RobinMulTraceClosed
import RobinMulH1
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000
theorem mul_H1_trace (K : CenteredRegion dim) (m : SmoothMultiplier dim) (u : H1 K.region) :
    H1Trace K (mulH1 K.region m u)=mulTraceValue K m (H1Trace K u) := by
  let v : H1TraceGraph K := (traceGraphEquiv K).symm u
  let w : H1TraceGraph K := mulTraceClosed K m v
  have hv : tracePhysical K v.val=u.val := trace_graph_inverse_val K u
  have hw : traceGraphEquiv K w=mulH1 K.region m u := by
    apply Subtype.ext
    exact (trace_graph_equiv_val K w).trans ((mul_trace_graph_bulk K m v.val).trans
      (congrArg (mulBulkGraph K.region m) hv))
  exact (congrArg (H1Trace K) hw.symm).trans ((trace_graph_equiv_trace K w).trans (mul_trace_graph_surface K m v.val))
#print axioms mul_H1_trace
end RobinFull
