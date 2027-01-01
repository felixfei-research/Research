import RobinScaleTraceGraphSmooth
import RobinClosureTransfer
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000
theorem scale_trace_closed_mem (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) (u : H1TraceGraph K) :
    scaleTraceGraph K a ha hd u.val∈H1TraceGraph (scaledCentered K a ha) := by
  let D := scaledCentered K a ha
  let T : TraceGraph K→TraceGraph D := scaleTraceGraph K a ha hd
  have hSub : MapsTo T (traceSmoothCore K : Set (TraceGraph K)) (closure (traceSmoothCore D : Set (TraceGraph D))) := by
    intro v hv
    rcases hv with ⟨f,hf,rfl⟩
    have he : T (traceJet K f hf)=traceJet D (scaleSmoothFun a f) (scale_smooth_contDiff a hf) :=
      scale_trace_jet K a ha hd hf
    exact he.symm ▸ subset_closure (show traceJet D (scaleSmoothFun a f) (scale_smooth_contDiff a hf) ∈
      (traceSmoothCore D : Set (TraceGraph D)) from ⟨_,scale_smooth_contDiff a hf,rfl⟩)
  exact closed_transfer (traceSmoothCore K : Set (TraceGraph K)) (traceSmoothCore D : Set (TraceGraph D))
    T (scaleTraceGraph_continuous K a ha hd) hSub u.property
def scaleTraceClosed (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) (u : H1TraceGraph K) :
    H1TraceGraph (scaledCentered K a ha) :=
  ⟨scaleTraceGraph K a ha hd u.val,scale_trace_closed_mem K a ha hd u⟩
#print axioms scale_trace_closed_mem
end RobinFull
