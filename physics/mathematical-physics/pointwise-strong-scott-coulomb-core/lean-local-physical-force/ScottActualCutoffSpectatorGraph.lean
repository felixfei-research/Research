import ScottActualForceGraphData
import ScottSpectatorGraphL2

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space 3))
set_option maxHeartbeats 1000000

/-- Scalar tag cutoffs preserve the actual ionic graph almost
everywhere, since the graph is a complex linear subspace. -/
theorem actual_cutoff_spectator_graph (C:H→ₗ.[ℂ] H)(U O:Space 3→H)(b:Space 3→ℝ)
    (hg:∀ᵐ x ∂(volume:Measure (Space 3)),(U x,O x)∈C.graph):
    ∀ᵐ x ∂(volume:Measure (Space 3)),(b x • U x,b x • O x)∈C.graph:=by
  filter_upwards [hg] with x hx
  change ((b x:ℂ) • U x,(b x:ℂ) • O x)∈C.graph
  exact C.graph.smul_mem (b x:ℂ) hx

theorem actual_cutoff_spectator_truncations (C:H→ₗ.[ℂ] H)(hC:IsSelfAdjoint C)
    (hpos:∀ v:C.domain,0≤(⟪(v:H),C v⟫_ℂ).re)
    (U O:L)(b:Space 3→ℝ)(hb:AEStronglyMeasurable b volume)(hB:∀ᵐ x ∂volume,|b x|≤1)
    (hg:∀ᵐ x ∂(volume:Measure (Space 3)),(U x,O x)∈C.graph):
    ∃ D:ℕ→H→L[ℂ] H,(∀ n z,0≤(⟪z,D n z⟫_ℂ).re) ∧
      Tendsto (fun n=>∫ x:Space 3,‖D n (b x • U x)-b x • O x‖^2) atTop (𝓝 0):=by
  letI:InnerProductSpace ℝ H:=InnerProductSpace.complexToReal
  have hU:=ScottFourier.bounded_real_weight_memLp b hb zero_le_one hB U (Lp.memLp U)
  have hO:=ScottFourier.bounded_real_weight_memLp b hb zero_le_one hB O (Lp.memLp O)
  exact ScottFourier.positive_selfadjoint_tag_graph_truncations C hC hpos _ _ hU hO
    (actual_cutoff_spectator_graph C U O b hg)

end
end ScottKinetic
#print axioms ScottKinetic.actual_cutoff_spectator_graph
#print axioms ScottKinetic.actual_cutoff_spectator_truncations
