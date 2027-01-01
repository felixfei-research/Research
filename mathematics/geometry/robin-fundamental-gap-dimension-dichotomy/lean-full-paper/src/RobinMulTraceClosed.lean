import RobinMulTraceGraphSmooth
import RobinClosureTransfer
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000
theorem mul_trace_closed_mem (K : CenteredRegion dim) (m : SmoothMultiplier dim) (u : H1TraceGraph K) :
    mulTraceGraph K m u.val∈H1TraceGraph K := by
  let T : TraceGraph K→L[ℝ]TraceGraph K := mulTraceGraph K m
  have hSub : MapsTo T (traceSmoothCore K : Set (TraceGraph K)) (closure (traceSmoothCore K : Set (TraceGraph K))) := by
    intro v hv
    rcases hv with ⟨f,hf,rfl⟩
    have he := mul_trace_jet K m hf
    exact he.symm ▸ subset_closure (show traceJet K (fun z=>m.f z*f z) (m.diff.mul hf) ∈
      (traceSmoothCore K : Set (TraceGraph K)) from ⟨_,m.diff.mul hf,rfl⟩)
  exact closed_transfer (traceSmoothCore K : Set (TraceGraph K)) (traceSmoothCore K : Set (TraceGraph K))
    T T.continuous hSub u.property
def mulTraceClosed (K : CenteredRegion dim) (m : SmoothMultiplier dim) : H1TraceGraph K→L[ℝ]H1TraceGraph K :=
  ((mulTraceGraph K m).comp (H1TraceGraph K).subtypeL).codRestrict _ (mul_trace_closed_mem K m)
#print axioms mul_trace_closed_mem
end RobinFull
