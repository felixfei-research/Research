import RobinUniformTraceSmooth
import RobinActualTraceExtension
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem uniform_trace_graph (K : CenteredRegion dim) {r R : ℝ} (hr : 0<r) (hR0 : 0≤R)
    (hb : ball K.center r⊆K.region.carrier) (hRadius : ∀ z∈K.region.carrier,‖z-K.center‖≤R)
    (u : H1TraceGraph K) (δ : ℝ) (hδ : 0<δ) (hδ2 : δ≤1/2) :
    ‖traceValueMap K u.val‖^2≤(uniformTraceA dim r R/δ)*‖massMap K.region.carrier (tracePhysical K u.val)‖^2+
      (uniformTraceB dim r R*δ)*(∑ i : Fin dim,‖partialMap K.region.carrier i (tracePhysical K u.val)‖^2) := by
  let S : Set (TraceGraph K) := {v | ‖traceValueMap K v‖^2≤
    (uniformTraceA dim r R/δ)*‖massMap K.region.carrier (tracePhysical K v)‖^2+
      (uniformTraceB dim r R*δ)*(∑ i : Fin dim,‖partialMap K.region.carrier i (tracePhysical K v)‖^2)}
  have hS : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  apply closure_minimal (s:=(traceSmoothCore K : Set (TraceGraph K))) _ hS u.property
  rintro v ⟨f,hf,rfl⟩
  exact uniform_smooth_trace_interpolation K hr hR0 hb hRadius f hf δ hδ hδ2

theorem uniform_trace_H1 (K : CenteredRegion dim) {r R : ℝ} (hr : 0<r) (hR0 : 0≤R)
    (hb : ball K.center r⊆K.region.carrier) (hRadius : ∀ z∈K.region.carrier,‖z-K.center‖≤R)
    (u : H1 K.region) (δ : ℝ) (hδ : 0<δ) (hδ2 : δ≤1/2) :
    ‖H1Trace K u‖^2≤(uniformTraceA dim r R/δ)*‖massMap K.region.carrier u.val‖^2+
      (uniformTraceB dim r R*δ)*(∑ i : Fin dim,‖partialMap K.region.carrier i u.val‖^2) := by
  let v := (traceGraphEquiv K).symm u
  have H := uniform_trace_graph K hr hR0 hb hRadius v δ hδ hδ2
  have hp : tracePhysical K v.val=u.val := by
    exact congrArg Subtype.val ((traceGraphEquiv K).apply_symm_apply u)
  rw [hp] at H
  exact H
#print axioms uniform_trace_graph
#print axioms uniform_trace_H1
end RobinFull
