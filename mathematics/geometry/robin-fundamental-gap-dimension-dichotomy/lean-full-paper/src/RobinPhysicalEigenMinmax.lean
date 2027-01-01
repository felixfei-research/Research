import RobinPhysicalTrial
import RobinActualTopRayleigh
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem robin_eigenvalue_nonnegative (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β) (k : ℕ) :
    0≤robinEigenvalue K β k := by
  let P := robinEigenPrefix K β (k+1)
  let i := Fin.last k
  have hμ := P.pos i
  have H := robin_gram_rayleigh K hβ hμ (P.v i) (P.eigen i)
  change ‖robinEnergyMass K β (P.v i)‖^2=P.μ i*‖P.v i‖^2 at H
  have hnorm := P.orthonormal.norm_eq_one i
  have hM:=robin_energy_mass_le K hβ (P.v i)
  rw [H,hnorm] at hM
  have hle : P.μ i≤1 := by simpa using hM
  change 0≤(P.μ i)⁻¹-1
  exact sub_nonneg.mpr (by simpa only [inv_one] using (inv_le_inv₀ (show 0<(1:ℝ) by norm_num) hμ).2 hle)

theorem robin_physical_trial_iff (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β) (k : ℕ) {E : ℝ} (hE : 0≤E) :
    RobinPhysicalTrial K β E (k+1) ↔ robinEigenvalue K β k≤E :=
  (robin_physical_trial_iff_energy K hβ E (k+1)).trans (robin_energy_trial_iff K β k hE)
#print axioms robin_eigenvalue_nonnegative
#print axioms robin_physical_trial_iff
end RobinFull
