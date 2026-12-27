import ScottCurriedIonicOffsetGraph

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {k n s:ℕ}
local notation "L" => Lp (SpinSpace (n+1) s) 2 (volume:Measure (Space ((k+3)+3)))
local notation "F" => Lp (SpinSpace n s) 2 (volume:Measure (Space (k+3)))
local notation "P" => Lp (SpinSpace (n+1) s) 2 (Measure.prod (volume:Measure (Space (k+3))) (volume:Measure (Space 3)))
set_option maxHeartbeats 1000000

theorem ionic_value_curry_bridge (idx:Fin (k+3)≃Fin n×Fin 3)(t:Fin s)(U:P)
    (g:Space 3→fermionicSector (s:=s) idx)
    (hg:g=ᵐ[volume] fun x=>spinIonicFiberMap idx t (productFiberLp U x))
    (hA:∀ᵐ x ∂(volume:Measure (Space 3)),∃ hU:MemLp (fun y=>spinTagSelect t (U (y,x))) 2 volume,
      hU.toLp _ ∈fermionicSector (s:=s) idx):
    ∀ᵐ x ∂(volume:Measure (Space 3)),∃ hU:MemLp (fun y=>spinTagSelect t (U (y,x))) 2 volume,
      ((g x:fermionicSector (s:=s) idx):F)=hU.toLp _:=by
  filter_upwards [hA,actual_product_memLp_slice U,hg] with x h hUx hCx
  obtain ⟨hU,hUa⟩:=h
  let v:fermionicSector (s:=s) idx:=⟨hU.toLp _,hUa⟩
  have hV:=spin_ionic_fiber_map_matches idx t U x hUx hU v rfl
  exact ⟨hU,congrArg Subtype.val (hCx.trans hV)⟩

end
end ScottKinetic
#print axioms ScottKinetic.ionic_value_curry_bridge
