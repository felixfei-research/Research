import ScottCurriedRepulsionBridge

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "G" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space (k+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 2100000

/-- The repulsive term in the actual curried ionic Hilbert equation is
the literal physical multiplication on each spin-resolved spectator
fibre. The multiplication preserves the ionic fermionic sector, so
the projection in the curried construction introduces no modification. -/
theorem curried_tag_repulsion_actual_fiber (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(a:ℝ)(t:Fin s)(u:(A).domain)
    (hu:(u:L)∈fermionicSector (tagProductIndex e idx)):
    let U:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e (u:L)
    ∀ᵐ x ∂(volume:Measure (Space 3)),
      ∃ hm:MemLp (fun y=>(a*remoteRepulsion idx y x) • spinTagSelect t (U (y,x))) 2 volume,
        ((curriedIonicFieldMap e idx t (actualTagRepulsionMap e idx a u) x:fermionicSector (s:=s) idx):F)=hm.toLp _:=by
  intro U
  let J:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e
  let W:=J (actualTagRepulsionMap e idx a u)
  let g:=curriedIonicFieldMap e idx t (actualTagRepulsionMap e idx a u)
  exact curried_repulsion_fiber_bridge idx a t U W g
    (actual_spectator_exchange_ae e idx (u:L) hu) (tag_repulsion_product_ae e idx a u)
    (curried_ionic_field_ae e idx t (actualTagRepulsionMap e idx a u))

end
end ScottKinetic
#print axioms ScottKinetic.curried_tag_repulsion_actual_fiber
