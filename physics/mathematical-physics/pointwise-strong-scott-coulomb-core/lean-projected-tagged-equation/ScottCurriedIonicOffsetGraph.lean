import ScottIonicCurryGraphBridge
import ScottCurriedIonicTagGraph

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s M:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "G" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space (k+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "P" => Lp (SpinSpace (n+1) s) 2 (Measure.prod (volume:Measure (Space (k+3))) (volume:Measure (Space 3)))
local notation "A" => actualFreeKinetic (H:=SpinSpace (n+1) s) (d:=(k+3)+3)
set_option maxHeartbeats 2000000

/-- Actual almost-everywhere ionic graph of the curried physical
spectator offset, in precisely the fermionic Hilbert space used by
the tagged kinetic operator. -/
theorem curried_ionic_offset_graph_ae (e:Fin ((k+3)+3)≃Fin (k+3)⊕Fin 3)
    (idx:Fin (k+3)≃Fin n×Fin 3)(R:Fin M→Space 3)(Z:Fin M→ℝ)(a E:ℝ)(t:Fin s)
    (u:(A).domain)(hu:(u:L)∈fermionicSector (tagProductIndex e idx)):
    let C:=scaledFermionicOffset (s:=s) idx R Z a E
    ∀ᵐ x ∂(volume:Measure (Space 3)),
      (curriedIonicFieldMap e idx t (u:L) x,
       curriedIonicFieldMap e idx t (taggedSpectatorOffsetField e idx R Z a E u) x)∈C.graph:=by
  intro C
  let J:=physicalCoordinateUnitary (H:=SpinSpace (n+1) s) e
  let U:=J (u:L)
  let O:=J (taggedSpectatorOffsetField e idx R Z a E u)
  let g:=curriedIonicFieldMap e idx t (u:L)
  let h:=curriedIonicFieldMap e idx t (taggedSpectatorOffsetField e idx R Z a E u)
  have hg:=curried_ionic_field_ae e idx t (u:L)
  have hh:=curried_ionic_field_ae e idx t (taggedSpectatorOffsetField e idx R Z a E u)
  exact ionic_graph_curry_bridge idx t C U O g h hg hh
    ((actual_shifted_ionic_fiber e idx R Z a E u hu).mono (fun _ hx=>hx t))


end
end ScottKinetic
#print axioms ScottKinetic.curried_ionic_offset_graph_ae
