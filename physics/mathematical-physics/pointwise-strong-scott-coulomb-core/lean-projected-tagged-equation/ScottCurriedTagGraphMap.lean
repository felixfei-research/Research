import ScottCurriedTagLaplacian

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap

private theorem map_four_zero {X Y:Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module ℂ X] [Module ℂ Y] (U:X→ₗ[ℂ] Y) (x y z w:X)
    (h:x+y+z+w=0): U x+U y+U z+U w=0:=by
  have h' := congrArg U h
  simpa only [map_add,map_zero] using h'

variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space (d+3)))
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "T" => Lp F 2 (volume:Measure (Space 3))
local notation "A" => actualFreeKinetic (H:=H) (d:=d+3)
local notation "B" => actualFreeKinetic (H:=F) (d:=3)
set_option maxHeartbeats 1500000

def physicalTaggedCurry (e:Fin (d+3)≃Fin d⊕Fin 3):L→ₗᵢ[ℂ] T:=
  (physicalCurryIsometry (H:=H) e).comp
    (physicalCoordinateUnitary (H:=H) e).toLinearIsometry

theorem physical_tagged_curry_graph (e:Fin (d+3)≃Fin d⊕Fin 3)(u:(A).domain):
    let U:=physicalTaggedCurry (H:=H) e
    ∃ v:(B).domain,(v:T)=U (u:L) ∧ B v=U (componentOnFull (selectedTagIndices e) u):=by
  intro U
  exact (B).mem_graph_iff.mp (actual_curried_tag_graph e u)

/-- Every actual full H² vector satisfying a four-term ambient L² equation
has the corresponding genuine Bochner tag kinetic equation. -/
theorem physical_tagged_curry_four_equation (e:Fin (d+3)≃Fin d⊕Fin 3)(u:(A).domain)
    (x y z:L)(he:componentOnFull (selectedTagIndices e) u+x+y+z=0):
    let U:=physicalTaggedCurry (H:=H) e
    ∃ v:(B).domain,(v:T)=U (u:L) ∧ B v+U x+U y+U z=0:=by
  intro U
  obtain ⟨v,hv,hK⟩:=physical_tagged_curry_graph e u
  refine ⟨v,hv,?_⟩
  have h4:=map_four_zero U.toLinearMap (componentOnFull (selectedTagIndices e) u) x y z he
  change U (componentOnFull (selectedTagIndices e) u)+U x+U y+U z=0 at h4
  exact calc
    _=U (componentOnFull (selectedTagIndices e) u)+U x+U y+U z:=congrArg (fun q:T=>q+U x+U y+U z) hK
    _=0:=h4

end
end ScottKinetic
#print axioms ScottKinetic.physical_tagged_curry_graph
#print axioms ScottKinetic.physical_tagged_curry_four_equation
