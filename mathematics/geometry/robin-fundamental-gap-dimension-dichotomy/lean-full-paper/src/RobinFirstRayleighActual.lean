import RobinPhysicalEigenMinmax
import RobinScaleNormalizedForms
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 900000
theorem robin_first_rayleigh_lower (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β) (u : H1 K.region) :
    robinEigenvalue K β 0*‖H1Mass K.region u‖^2≤robinActualQ K β u := by
  let P:=robinEigenPrefix K β 1
  let μ:=P.μ 0
  have hμ : 0<μ:=P.pos 0
  have H:=P.maximal 0 (robinEnergyEquiv K β u) (fun j hj=>False.elim (by omega))
  change ‖robinEnergyMass K β (robinEnergyEquiv K β u)‖^2≤μ*‖robinEnergyEquiv K β u‖^2 at H
  rw [robin_energy_equiv_norm K hβ] at H
  have hm : robinEnergyMass K β (robinEnergyEquiv K β u)=H1Mass K.region u := by
    change H1Mass K.region ((robinEnergyEquiv K β).symm (robinEnergyEquiv K β u))=_
    rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [hm] at H
  have H' : ‖H1Mass K.region u‖^2/μ≤‖H1Mass K.region u‖^2+robinActualQ K β u :=
    (div_le_iff₀ hμ).2 (by rwa [mul_comm])
  change (μ⁻¹-1)*‖H1Mass K.region u‖^2≤_
  rw [div_eq_inv_mul] at H'
  nlinarith
theorem robin_first_rayleigh_upper (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β)
    (u : H1 K.region) (hu : ‖H1Mass K.region u‖≠0) :
    robinEigenvalue K β 0≤robinActualQ K β u/‖H1Mass K.region u‖^2 :=
  (le_div_iff₀ (sq_pos_of_ne_zero hu)).2 (robin_first_rayleigh_lower K hβ u)
theorem robin_first_le_second (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β) :
    robinEigenvalue K β 0≤robinEigenvalue K β 1 := by
  let E:=robinEigenvalue K β 1
  have hE : 0≤E:=robin_eigenvalue_nonnegative K hβ 1
  obtain ⟨u,hu,hQ⟩:=(robin_physical_trial_iff K hβ 1 hE).2 le_rfl
  have hn : ‖H1Mass K.region (u 0)‖=1:=hu.norm_eq_one 0
  have H:=hQ (fun i=>if i=0 then 1 else 0)
  have hsum : (∑ i : Fin 2,(if i=0 then (1:ℝ) else 0)•u i)=u 0 := by simp
  rw [hsum] at H
  have hsum' : (∑ i : Fin 2,(if i=0 then (1:ℝ) else 0)^2)=1 := by simp
  rw [hsum',mul_one] at H
  have H' := robin_first_rayleigh_lower K hβ (u 0)
  rw [hn,one_pow,mul_one] at H'
  exact H'.trans H
#print axioms robin_first_rayleigh_lower
#print axioms robin_first_rayleigh_upper
#print axioms robin_first_le_second
end RobinFull
