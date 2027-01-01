import RobinEnergyForm
import EndoOrderedEigenPrefix
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Topology
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 500000

theorem robin_energy_mass_injective (K : CenteredRegion dim) (β : ℝ) :
    Function.Injective (robinEnergyMass K β) := by
  exact (actual_H1_mass_injective K.region).comp (robinEnergyEquiv K β).symm.injective

theorem robin_energy_mass_compact (K : CenteredRegion dim) (β : ℝ) :
    EndoSequentialCompactLinear (E:=RobinEnergySpace K β) (F:=BulkL2 K.region.carrier) (robinEnergyMass K β) := by
  intro u hu
  obtain ⟨M,hM⟩:=hu
  let L := (robinEnergyEquiv K β).symm.toContinuousLinearMap
  have hML : ∀ n,‖L (u n)‖≤‖L‖*M := fun n=>
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))
  obtain ⟨v,φ,hφ,hv,h,hw⟩:=H1_physical_rellich K.region (fun n=>L (u n)) (‖L‖*M) hML
  exact ⟨H1Mass K.region v,φ,hφ,h⟩

theorem robin_energy_mass_le (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β)
    (u : RobinEnergySpace K β) : ‖robinEnergyMass K β u‖^2≤‖u‖^2 := by
  let v := (robinEnergyEquiv K β).symm u
  have hv : robinEnergyEmbedding K β v = u.val :=
    congrArg Subtype.val ((robinEnergyEquiv K β).apply_symm_apply u)
  have H := robinEnergy_norm K hβ v
  rw [hv] at H
  change ‖u‖^2=_ at H
  change ‖H1Mass K.region v‖^2≤‖u‖^2
  rw [H]
  linarith [Finset.sum_nonneg (fun i (_ : i∈Finset.univ)=>sq_nonneg ‖partialMap K.region.carrier i v.val‖),
    mul_nonneg hβ (sq_nonneg ‖H1Trace K v‖)]

#print axioms robin_energy_mass_injective
#print axioms robin_energy_mass_compact
#print axioms robin_energy_mass_le
end RobinFull
