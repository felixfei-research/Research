import ScottActualForceGraphData

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
local notation "L" => Lp H 2 (volume:Measure (Space 3))
local notation "B" => actualFreeKinetic (H:=H) (d:=3)

theorem actual_force_graph_from_exists (U O N W:L)(V:Space 3→ℝ)
    (he:∃ v:(B).domain,(v:L)=U ∧ B v+O+N+W=0)
    (hN:∀ᵐ x ∂(volume:Measure (Space 3)),N x=(-V x) • U x)
    (hO:∀ᵐ x ∂(volume:Measure (Space 3)),0≤(⟪U x,O x⟫_ℂ).re)
    (hW:∀ᵐ x ∂(volume:Measure (Space 3)),0≤(⟪U x,W x⟫_ℂ).re):
    ActualForceGraphData U O W V:=by
  obtain ⟨v,hv,heq⟩:=he
  exact actual_force_graph_from_four_fields U O N W V v hv heq hN hO hW

end
end ScottKinetic
#print axioms ScottKinetic.actual_force_graph_from_exists
