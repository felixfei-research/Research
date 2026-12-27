import ScottLiteralRepulsionPositivity

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 1200000

/-- Actual nonnegative repulsion form on each curried spin-resolved
fermionic ionic fibre of a physical antisymmetric H² vector. -/
theorem actual_curried_repulsion_nonneg (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(a:ℝ)(ha:0≤a)(t:Fin s)(u:(A).domain)
    (hu:(u:L)∈fermionicSector (tagProductIndex e idx)):
    let g:=curriedIonicFieldMap e idx t (u:L)
    let h:=curriedIonicFieldMap e idx t (actualTagRepulsionMap e idx a u)
    ∀ᵐ x ∂(volume:Measure (Space 3)),0≤(⟪g x,h x⟫_ℂ).re:=by
  intro g h
  let U:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e (u:L)
  exact actual_repulsion_fiber_nonneg_bridge idx t a ha U g h
    (curried_ionic_value_actual_fiber e idx t (u:L) hu)
    (curried_tag_repulsion_actual_fiber e idx a t u hu)

end
end ScottKinetic
#print axioms ScottKinetic.actual_curried_repulsion_nonneg
