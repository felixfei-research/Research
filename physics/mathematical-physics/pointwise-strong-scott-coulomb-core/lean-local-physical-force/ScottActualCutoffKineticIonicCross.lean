import ScottActualPhysicalRepulsionCross

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
local notation "B" => actualFreeKinetic (H:=H) (d:=3)
local notation "L" => Lp H 2 (volume:Measure (Space 3))
set_option maxHeartbeats 1000000

/-- Actual kinetic/ionic cross pairing for the analytic cutoff graph,
via the genuine tag operator and the true cutoff spectator graph. -/
theorem actual_cutoff_kinetic_ionic_cross (C:H→ₗ.[ℂ] H)(hC:IsSelfAdjoint C)
    (hpos:∀ w:C.domain,0≤(⟪(w:H),C w⟫_ℂ).re)
    (G T O:Space 3→H)(seq:ℕ→Space 3→H)(h:ScottFourier.TagGraphApprox G T seq)
    (hO:MemLp O 2 volume)(hgo:∀ᵐ x ∂(volume:Measure (Space 3)),(G x,O x)∈C.graph):
    0≤(∫ x:Space 3,⟪T x,O x⟫_ℂ).re:=by
  obtain ⟨v,hv,hTv⟩:=tag_graph_approx_actual_domain G T seq h
  let w:=hO.toLp O
  have hG:(v:L)=ᵐ[volume] G:=by
    rw [hv]
    exact h.hU.coeFn_toLp
  have hW:w=ᵐ[volume] O:=hO.coeFn_toLp
  have hCGraph:∀ᵐ x ∂(volume:Measure (Space 3)),((v:L) x,w x)∈C.graph:=by
    filter_upwards [hG,hW,hgo] with x h1 h2 h3
    rw [h1,h2]
    exact h3
  have hp:=actual_kinetic_spectator_pair C hC hpos v w hCGraph
  rw [hTv,show w=hO.toLp O from rfl,ScottFourier.l2_inner_physical] at hp
  exact hp

end
end ScottKinetic
#print axioms ScottKinetic.actual_cutoff_kinetic_ionic_cross
