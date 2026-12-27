import ScottActualPhysicalCutoffForce

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
local notation "L" => Lp H 2 (volume:Measure (Space 3))
local notation "B" => actualFreeKinetic (H:=H) (d:=3)
set_option maxHeartbeats 1000000

/-- Converse of the actual analytic tag graph approximation: its
L² limits are in the true free tag kinetic graph. In particular
the derived cutoff graph lies in the actual free operator domain. -/
theorem tag_graph_approx_actual_graph (U T:Space 3→H)(seq:ℕ→Space 3→H)
    (h:ScottFourier.TagGraphApprox U T seq):
    (h.hU.toLp U,h.hT.toLp T)∈(B).graph:=by
  have hU:=ScottFourier.actual_real_l2_convergence U seq h.hU h.mem h.err
  have hT:=ScottFourier.actual_real_l2_convergence T _ h.hT h.memT h.errT
  have hg (n:ℕ):((h.mem n).toLp (seq n),(h.memT n).toLp (ScottFourier.realNegLap (seq n)))∈(B).graph:=by
    let v:=compactFreeDom (seq n) (h.smooth n).1 (h.smooth n).2
    refine (B).mem_graph_iff.mpr ⟨v,?_,?_⟩
    · rfl
    · rw [compact_free_map]
      apply Lp.ext
      exact (compact_component_ae Finset.univ (seq n) (h.smooth n).1 (h.smooth n).2).trans
        ((h.memT n).coeFn_toLp.symm)
  have hB:IsSelfAdjoint (B):=actual_free_kinetic_selfadjoint
  exact hB.isClosed.mem_of_tendsto (hU.prodMk_nhds hT) (Eventually.of_forall hg)

/-- Actual kinetic graph of a cutoff field from the established
strong cutoff approximation. -/
theorem tag_graph_approx_actual_domain (U T:Space 3→H)(seq:ℕ→Space 3→H)
    (h:ScottFourier.TagGraphApprox U T seq):
    ∃ v:(B).domain,(v:L)=h.hU.toLp U ∧ B v=h.hT.toLp T:=
  (B).mem_graph_iff.mp (tag_graph_approx_actual_graph U T seq h)

end
end ScottKinetic
#print axioms ScottKinetic.tag_graph_approx_actual_graph
#print axioms ScottKinetic.tag_graph_approx_actual_domain
