import RobinScaleSmoothGraph
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology
namespace RobinFull
variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
theorem closed_transfer (S : Set E) (T : Set F) (f : E→F) (hf : Continuous f)
    (h : MapsTo f S (closure T)) {x : E} (hx : x∈closure S) : f x∈closure T :=
  closure_minimal h (isClosed_closure.preimage hf) hx
#print axioms closed_transfer
end RobinFull
