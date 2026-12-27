import ScottActualCutoffSpectatorGraph

namespace ScottKinetic
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal InnerProductSpace Topology BigOperators LinearPMap
variable {d:ℕ}{H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
local notation "L" => Lp H 2 (volume:Measure (Space d))
local notation "A" => actualFreeKinetic (H:=H) (d:=d)
set_option maxHeartbeats 1200000

/-- Kinetic pairing with any bounded positive spectator coefficient,
on the true tag kinetic graph, derived directly by Fourier unitarity
and commutation. No L¹ or cutoff assumptions needed. -/
theorem actual_kinetic_positive_coefficient (S:H→L[ℂ] H)
    (hS:∀ z,0≤(⟪z,S z⟫_ℂ).re)(u:(A).domain):
    0≤(⟪A u,S.compLpL 2 volume (u:L)⟫_ℂ).re:=by
  let F:=actualFourierUnitary (H:=H) (d:=d)
  let P:=S.compLpL 2 (volume:Measure (Space d))
  have h1:⟪F (A u),F (P (u:L))⟫_ℂ=⟪A u,P (u:L)⟫_ℂ:=F.inner_map_map _ _
  change 0≤(⟪A u,P (u:L)⟫_ℂ).re
  rw [←h1]
  have h2:F (P (u:L))=P (F (u:L)):=actual_coefficient_fourier_commute S (u:L)
  rw [h2,L2.inner_def]
  change 0≤Complex.reCLM (∫ k:Space d,⟪F (A u) k,P (F (u:L)) k⟫_ℂ)
  rw [←Complex.reCLM.integral_comp_comm (L2.integrable_inner (F (A u)) (P (F (u:L))))]
  apply integral_nonneg_of_ae
  filter_upwards [actual_free_kinetic_fourier_graph u,S.coeFn_compLpL (F (u:L))] with k hk hs
  change 0≤(⟪F (A u) k,P (F (u:L)) k⟫_ℂ).re
  rw [hk,hs]
  change 0≤(⟪(kineticWeight k:ℂ) • F (u:L) k,S (F (u:L) k)⟫_ℂ).re
  rw [inner_smul_left,Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_nonneg (kinetic_weight_nonnegative k) (hS _)

end
end ScottKinetic
#print axioms ScottKinetic.actual_kinetic_positive_coefficient
