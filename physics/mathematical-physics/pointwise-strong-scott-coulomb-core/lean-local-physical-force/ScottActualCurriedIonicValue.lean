import ScottIonicValueCurryBridge

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "G" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space (k+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
set_option maxHeartbeats 1200000

/-- The curried ionic field of an actual antisymmetric physical L²
state equals the literal spin-selected product-space fibre a.e. -/
theorem curried_ionic_value_actual_fiber (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s)(u:L)(hu:u∈fermionicSector (tagProductIndex e idx)):
    let U:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e u
    ∀ᵐ x ∂(volume:Measure (Space 3)),∃ hU:MemLp (fun y=>spinTagSelect t (U (y,x))) 2 volume,
      ((curriedIonicFieldMap e idx t u x:fermionicSector (s:=s) idx):F)=hU.toLp _:=by
  intro U
  exact ionic_value_curry_bridge idx t U (curriedIonicFieldMap e idx t u)
    (curried_ionic_field_ae e idx t u)
    ((actual_spin_resolved_spectator_fiber e idx u hu).mono (fun _ hx=>hx t))

end
end ScottKinetic
#print axioms ScottKinetic.curried_ionic_value_actual_fiber
