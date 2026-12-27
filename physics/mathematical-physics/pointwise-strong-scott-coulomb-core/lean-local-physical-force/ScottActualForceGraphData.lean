import ScottPhysicalNuclearSign
import ScottActualCurriedOffsetPositive

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
local notation "L" => Lp H 2 (volume:Measure (Space 3))
local notation "B" => actualFreeKinetic (H:=H) (d:=3)
set_option maxHeartbeats 1000000

/-- Actual graph data used by the local force proof: derived from a
genuine free tag graph and the four literal L² fields. -/
structure ActualForceGraphData (U O W:L)(V:Space 3→ℝ) : Prop where
  witness:∃ v:(B).domain, (v:L)=U ∧ ∃ seq:ℕ→Space 3→H,
    ScottFourier.TagGraphApprox U (B v) seq ∧
    (∀ᵐ x ∂(volume:Measure (Space 3)),B v x+O x+W x=V x • U x) ∧
    (∀ᵐ x ∂(volume:Measure (Space 3)),0≤⟪U x,O x⟫_ℝ) ∧
    (∀ᵐ x ∂(volume:Measure (Space 3)),0≤⟪U x,W x⟫_ℝ)

theorem actual_force_graph_from_four_fields (U O N W:L)(V:Space 3→ℝ)
    (v:(B).domain)(hv:(v:L)=U)(he:B v+O+N+W=0)
    (hN:∀ᵐ x ∂(volume:Measure (Space 3)),N x=(-V x) • U x)
    (hO:∀ᵐ x ∂(volume:Measure (Space 3)),0≤(⟪U x,O x⟫_ℂ).re)
    (hW:∀ᵐ x ∂(volume:Measure (Space 3)),0≤(⟪U x,W x⟫_ℂ).re):
    ActualForceGraphData U O W V:=by
  have hEq:=four_field_positive_rhs_ae (B v) O N W U V he hN
  obtain ⟨seq,hseq⟩:=actual_free_tag_graph_approx v
  rw [hv] at hseq
  exact ⟨v,hv,seq,hseq,hEq,hO,hW⟩

end
end ScottKinetic
#print axioms ScottKinetic.actual_force_graph_from_four_fields
