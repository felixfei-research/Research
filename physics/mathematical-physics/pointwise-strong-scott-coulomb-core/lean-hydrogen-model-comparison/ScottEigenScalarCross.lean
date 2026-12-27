import ScottActualGroundPhysicalRaw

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

/-- For the actual free cutoff graph, the cross term with any
nonnegative scalar multiple of the same value is nonnegative. -/
theorem actual_tag_scalar_cross (G T:X→H)(seq:ℕ→X→H)(h:TagGraphApprox G T seq)
    (O:X→H)(hO:MemLp O 2 volume){μ:ℝ}(hμ:0≤μ)
    (hEq:O=ᵐ[volume] fun x=>μ • G x):
    0≤(∫ x:X,⟪T x,O x⟫_ℂ).re:=by
  obtain ⟨v,hv,hTv⟩:=tag_graph_approx_actual_domain G T seq h
  have hV:(v:L)=ᵐ[volume] G:=by rw [hv];exact h.hU.coeFn_toLp
  have ho:hO.toLp O=(μ:ℂ) • (v:L):=by
    apply Lp.ext
    filter_upwards [hO.coeFn_toLp,hEq,hV,Lp.coeFn_smul (μ:ℂ) (v:L)] with x hx he hv hs
    rw [hx,he,hs]
    change μ • G x=(μ:ℂ) • (v:L) x
    rw [hv]
    exact RCLike.real_smul_eq_coe_smul (K:=ℂ) μ (G x)
  have hP:=actual_free_kinetic_nonnegative v
  have hC:0≤(⟪B v,hO.toLp O⟫_ℂ).re:=by
    rw [ho,inner_smul_right,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      ←inner_conj_symm,Complex.conj_re]
    exact mul_nonneg hμ hP
  rw [hTv,l2_inner_physical] at hC
  exact hC

end
end ScottKinetic
#print axioms ScottKinetic.actual_tag_scalar_cross
