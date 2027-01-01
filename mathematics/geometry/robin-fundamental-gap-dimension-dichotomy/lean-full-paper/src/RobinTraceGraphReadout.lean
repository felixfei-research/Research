import RobinSmoothGraphFacts
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
theorem trace_graph_ext (K : CenteredRegion dim) {u v : TraceGraph K}
    (h1 : tracePhysical K u=tracePhysical K v) (h2 : traceValueMap K u=traceValueMap K v) : u=v := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  exact Prod.ext h1 h2

theorem trace_graph_equiv_val (K : CenteredRegion dim) (u : H1TraceGraph K) :
    (traceGraphEquiv K u).val=tracePhysical K u.val := rfl
theorem trace_graph_equiv_trace (K : CenteredRegion dim) (u : H1TraceGraph K) :
    H1Trace K (traceGraphEquiv K u)=traceValueMap K u.val := by
  change traceValueMap K ((traceGraphEquiv K).symm (traceGraphEquiv K u)).val=_
  rw [(traceGraphEquiv K).symm_apply_apply]

theorem trace_graph_inverse_val (K : CenteredRegion dim) (u : H1 K.region) :
    tracePhysical K ((traceGraphEquiv K).symm u).val=u.val :=
  congrArg Subtype.val ((traceGraphEquiv K).apply_symm_apply u)

#print axioms trace_graph_ext
#print axioms trace_graph_equiv_trace
#print axioms trace_graph_inverse_val
end RobinFull
