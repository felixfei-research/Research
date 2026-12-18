import WiredExhaustion
import WiredRegularizedOrder
open Set Filter Topology Submodule
open scoped ENNReal InnerProductSpace
namespace WiredTransfer

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

noncomputable def regularizedKernel (N : Network V E) (ε : ℝ) (e f : E) : ℝ :=
  regularized N ε (vertexDelta f) e

noncomputable def finiteWiredKernel (N : Network V E) (s : Finset V) (e f : E) : ℝ :=
  finiteWiredProjection N s (vertexDelta f) e

noncomputable def wiredKernel (N : Network V E) (e f : E) : ℝ :=
  wiredProjection N (vertexDelta f) e

theorem same_wired_kernel_both_limits (N : Network V E) (e f : E) :
    Tendsto (fun ε=>regularizedKernel N ε e f) (𝓝[>] 0) (𝓝 (wiredKernel N e f)) ∧
    Tendsto (fun s=>finiteWiredKernel N s e f) atTop (𝓝 (wiredKernel N e f)) := by
  exact ⟨(vertexEval E e).continuous.continuousAt.tendsto.comp
      (wired_transfer_strong_limit N (vertexDelta f)),
    (vertexEval E e).continuous.continuousAt.tendsto.comp
      (finite_wiring_strong_limit N (vertexDelta f))⟩

theorem edgeColumn_exact_orientation (N : Network V E) (v : V) (e : E) :
    edgeColumn N v e = Real.sqrt (N.conductance e) *
      ((if N.head e=v then (1:ℝ) else 0)-(if N.tail e=v then 1 else 0)) := by
  change edgeGrad N (vertexDelta v) e=_
  simp [edgeGrad,vertexDelta,lp.single_apply,Pi.single_apply,eq_comm]

end WiredTransfer
