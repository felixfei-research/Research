import ScottIonicCurryFiberBridge

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s:ℕ}
local notation "G" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space (k+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "P" => Lp (SpinSpace (n+1) s) 2 (Measure.prod (volume:Measure (Space (k+3))) (volume:Measure (Space 3)))
set_option maxHeartbeats 1000000

/-- Transport the actual spin-resolved graph from product L² fibres
to the curried Bochner representative using the verified fibre map. -/
theorem ionic_graph_curry_bridge (idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s)
    (C:fermionicSector (s:=s) idx→ₗ.[ℂ] fermionicSector (s:=s) idx)
    (U O:P)(g h:Space 3→fermionicSector (s:=s) idx)
    (hg:g=ᵐ[volume] fun x=>spinIonicFiberMap idx t (productFiberLp U x))
    (hh:h=ᵐ[volume] fun x=>spinIonicFiberMap idx t (productFiberLp O x))
    (hC:∀ᵐ x ∂(volume:Measure (Space 3)),
      ∃ hU:MemLp (fun y=>spinTagSelect t (U (y,x))) 2 volume,
      ∃ hO:MemLp (fun y=>spinTagSelect t (O (y,x))) 2 volume,
      ∃ w:C.domain,((w:fermionicSector (s:=s) idx):F)=hU.toLp _ ∧
        ((C w:fermionicSector (s:=s) idx):F)=hO.toLp _):
    ∀ᵐ x ∂(volume:Measure (Space 3)),(g x,h x)∈C.graph:=by
  filter_upwards [hC,actual_product_memLp_slice U,actual_product_memLp_slice O,hg,hh] with x hc hxU hxO h1 h2
  obtain ⟨hmU,hmO,v,hv⟩:=hc
  have hU':spinIonicFiberMap idx t (productFiberLp U x)=(v:fermionicSector (s:=s) idx):=
    spin_ionic_fiber_map_matches idx t U x hxU hmU (v:fermionicSector (s:=s) idx) hv.1
  have hO':spinIonicFiberMap idx t (productFiberLp O x)=C v:=
    spin_ionic_fiber_map_matches idx t O x hxO hmO (C v) hv.2
  exact C.mem_graph_iff.mpr ⟨v,(h1.trans hU').symm,(h2.trans hO').symm⟩

end
end ScottKinetic
#print axioms ScottKinetic.ionic_graph_curry_bridge
