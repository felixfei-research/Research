import ScottActualKineticPositiveCoefficient
import ScottTagGraphApproxConverse

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local instance : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
local notation "L" => Lp H 2 (volume:Measure (Space 3))
local notation "B" => actualFreeKinetic (H:=H) (d:=3)
set_option maxHeartbeats 1000000

/-- Actual nonnegative kinetic/ionic cross pairing on the true tag
kinetic graph. Strong Yosida approximation follows from the actual
positive self-adjoint ionic domain, not assumed truncations. -/
theorem actual_kinetic_spectator_pair (C:H→ₗ.[ℂ] H)(hC:IsSelfAdjoint C)
    (hpos:∀ w:C.domain,0≤(⟪(w:H),C w⟫_ℂ).re)
    (u:(B).domain)(O:L)
    (hg:∀ᵐ x ∂(volume:Measure (Space 3)),((u:L) x,O x)∈C.graph):
    0≤(⟪B u,O⟫_ℂ).re:=by
  obtain ⟨D,hD,hApprox⟩:=ScottFourier.positive_selfadjoint_tag_graph_truncations C hC hpos
    (u:L) O (Lp.memLp (u:L)) (Lp.memLp O) hg
  let P:=fun n=>(D n).compLpL 2 (volume:Measure (Space 3)) (u:L)
  have hm (n:ℕ):MemLp (fun x=>D n ((u:L) x)) 2 volume:=(D n).comp_memLp' (Lp.memLp (u:L))
  have hc:=ScottFourier.actual_real_l2_convergence O (fun n x=>D n ((u:L) x))
    (Lp.memLp O) hm hApprox
  have hPo:Tendsto P atTop (𝓝 O):=by
    rw [Lp.toLp_coeFn] at hc
    refine hc.congr ?_
    intro n
    apply Lp.ext
    exact ((hm n).coeFn_toLp).trans ((D n).coeFn_compLpL (u:L)).symm
  have hpair:Tendsto (fun n=>(⟪B u,P n⟫_ℂ).re) atTop (𝓝 (⟪B u,O⟫_ℂ).re):=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_const_nhds.inner hPo)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hpair
    (fun n=>actual_kinetic_positive_coefficient (D n) (hD n) u)

end
end ScottKinetic
#print axioms ScottKinetic.actual_kinetic_spectator_pair
