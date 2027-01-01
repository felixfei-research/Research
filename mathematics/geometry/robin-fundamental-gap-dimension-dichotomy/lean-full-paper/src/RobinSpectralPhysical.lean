import RobinInfiniteDimension
import RobinGenericSpectral
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 500000

theorem robin_energy_infinite (K : CenteredRegion dim) (β : ℝ) :
    ¬FiniteDimensional ℝ (RobinEnergySpace K β) := by
  intro h
  letI : FiniteDimensional ℝ (RobinEnergySpace K β) := h
  exact H1_infinite_dimensional K.region (FiniteDimensional.of_injective
    (robinEnergyEquiv K β).toLinearEquiv.toLinearMap (robinEnergyEquiv K β).injective)

theorem robin_exact_prefix_exists (K : CenteredRegion dim) (β : ℝ) (N : ℕ) :
    Nonempty (EndoEigenPrefix (E:=RobinEnergySpace K β) (F:=BulkL2 K.region.carrier) (robinEnergyMass K β) N) := by
  apply endo_eigen_prefix_nonempty
  · exact robin_energy_mass_injective K β
  · exact robin_energy_mass_compact K β
  · exact robin_energy_infinite K β

def robinEigenPrefix (K : CenteredRegion dim) (β : ℝ) (N : ℕ) :
    EndoEigenPrefix (E:=RobinEnergySpace K β) (F:=BulkL2 K.region.carrier) (robinEnergyMass K β) N :=
  Classical.choice (robin_exact_prefix_exists K β N)

def robinEigenvalue (K : CenteredRegion dim) (β : ℝ) (k : ℕ) : ℝ :=
  ((robinEigenPrefix K β (k+1)).μ (Fin.last k))⁻¹-1

theorem robin_energy_trial_iff (K : CenteredRegion dim) (β : ℝ)
    (k : ℕ) {E : ℝ} (hE : 0≤E) :
    EndoMassTrial (H:=RobinEnergySpace K β) (F:=BulkL2 K.region.carrier) (robinEnergyMass K β) E (k+1) ↔ robinEigenvalue K β k≤E :=
  prefix_energy_trial_iff (H:=RobinEnergySpace K β) (F:=BulkL2 K.region.carrier) k (robinEigenPrefix K β (k+1)) hE

#print axioms robin_energy_infinite
#print axioms robin_exact_prefix_exists
#print axioms robin_energy_trial_iff
end RobinFull
