import ScottCurriedTagGraphMap

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H K:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
    [NormedAddCommGroup K][InnerProductSpace ℂ K][CompleteSpace K]
local notation "L" => Lp H 2 (volume:Measure (Space (d+3)))
local notation "F" => Lp H 2 (volume:Measure (Space d))
local notation "T" => Lp F 2 (volume:Measure (Space 3))
local notation "Q" => Lp K 2 (volume:Measure (Space 3))
local notation "A" => actualFreeKinetic (H:=H) (d:=d+3)
local notation "B" => actualFreeKinetic (H:=F) (d:=3)
local notation "C" => actualFreeKinetic (H:=K) (d:=3)
set_option maxHeartbeats 1500000

/-- Any bounded coefficient extraction commutes with the actual
curried tag-space kinetic graph, on the entire physical full H² domain. -/
theorem physical_curried_coefficient_graph (e:Fin (d+3)≃Fin d⊕Fin 3)
    (S:F→L[ℂ] K)(u:(A).domain):
    let U: L→L[ℂ] Q:=(S.compLpL 2 volume).comp (physicalTaggedCurry (H:=H) e).toContinuousLinearMap
    (U (u:L),U (componentOnFull (selectedTagIndices e) u))∈(C).graph:=by
  intro U
  let P:T→L[ℂ] Q:=S.compLpL 2 volume
  let J:L→ₗᵢ[ℂ] T:=physicalTaggedCurry e
  obtain ⟨v,hv,hK⟩:=physical_tagged_curry_graph e u
  change (v:T)=J (u:L) at hv
  change B v=J (componentOnFull (selectedTagIndices e) u) at hK
  have h:(P (v:T),P (B v))∈(C).graph:=coefficient_free_graph S v
  rw [hv,hK] at h
  exact h

end
end ScottKinetic
#print axioms ScottKinetic.physical_curried_coefficient_graph
