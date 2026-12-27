import ScottEigenScalarCross

namespace ScottKinetic
noncomputable section
open ScottFourier MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local instance : InnerProductSpace ℝ H:=InnerProductSpace.complexToReal
local notation "X" => Space 3
local notation "L" => Lp H 2 (volume:Measure X)
local notation "B" => actualFreeKinetic (H:=H) (d:=3)
set_option maxHeartbeats 700000

/-- An actual negative-energy one-body eigenfunction, with the
literal nucleus multiplier, provides the uncut positive force graph.
No many-body Rayleigh minimum is imposed on excited eigenstates. -/
theorem actual_negative_eigen_force_data (u:(B).domain)(μ:ℝ)(hμ:0≤μ)(V:X→ℝ)
    (he:∀ᵐ x ∂(volume:Measure X),B u x+μ • (u:L) x=V x • (u:L) x):
    ActualForceGraphData (u:L) ((μ:ℂ) • (u:L)) (0:L) V:=by
  obtain ⟨seq,hseq⟩:=actual_free_tag_graph_approx u
  have ho:((μ:ℂ) • (u:L):L)=ᵐ[volume] fun x=>μ • (u:L) x:=by
    filter_upwards [Lp.coeFn_smul (μ:ℂ) (u:L)] with x hx
    change ((μ:ℂ) • (u:L):L) x=(μ:ℝ) • (u:L) x
    exact hx.trans (RCLike.real_smul_eq_coe_smul (K:=ℂ) μ ((u:L) x)).symm
  have h0:∀ᵐ x ∂(volume:Measure X),(0:L) x=0:=Lp.coeFn_zero H 2 volume
  refine ⟨u,rfl,seq,hseq,?_,?_,?_⟩
  · filter_upwards [he,ho,h0] with x hx hO hW
    rw [hO,hW,add_zero]
    exact hx
  · filter_upwards [ho] with x hx
    rw [hx,real_inner_smul_right]
    exact mul_nonneg hμ (real_inner_self_nonneg)
  · filter_upwards [h0] with x hx
    rw [hx,inner_zero_right]

end
end ScottKinetic
#print axioms ScottKinetic.actual_negative_eigen_force_data
