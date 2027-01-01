import RobinScalePhysicalForm
import RobinSpectralPhysical
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped NNReal ENNReal Pointwise Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
def RobinPhysicalTrial (K : CenteredRegion dim) (β E : ℝ) (d : ℕ) : Prop :=
  ∃ u : Fin d→H1 K.region, Orthonormal ℝ (H1Mass K.region ∘ u) ∧
    ∀ a : Fin d→ℝ, robinActualQ K β (∑ i,a i•u i)≤E*(∑ i,(a i)^2)

theorem robin_energy_equiv_norm (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β) (u : H1 K.region) :
    ‖robinEnergyEquiv K β u‖^2=‖H1Mass K.region u‖^2+robinActualQ K β u := by
  change ‖robinEnergyEmbedding K β u‖^2=_
  rw [robinEnergy_norm K hβ u,robinActualQ,add_assoc]

theorem robin_physical_trial_iff_energy (K : CenteredRegion dim) {β : ℝ} (hβ : 0≤β) (E : ℝ) (d : ℕ) :
    RobinPhysicalTrial K β E d ↔ EndoMassTrial (H:=RobinEnergySpace K β) (F:=BulkL2 K.region.carrier) (robinEnergyMass K β) E d := by
  let L := robinEnergyEquiv K β
  constructor
  · rintro ⟨u,hu,h⟩
    refine ⟨fun i=>L (u i),?_,?_⟩
    · have hM : (robinEnergyMass K β) ∘ (fun i=>L (u i))=H1Mass K.region ∘ u := by
        funext i
        change H1Mass K.region (L.symm (L (u i)))=H1Mass K.region (u i)
        rw [L.symm_apply_apply]
      rwa [hM]
    · intro a
      have hM : ‖H1Mass K.region (∑ i,a i•u i)‖^2=∑ i,(a i)^2 := by
        rw [map_sum]
        simp_rw [map_smul]
        exact endo_ortho_sum_norm hu a
      have H : (∑ i,a i•L (u i))=L (∑ i,a i•u i) := by simp
      rw [H]
      have hN := robin_energy_equiv_norm K hβ (∑ i,a i•u i)
      change ‖L (∑ i,a i•u i)‖^2=_ at hN
      rw [hN,hM]
      linarith [h a]
  · rintro ⟨v,hv,h⟩
    let u := fun i=>L.symm (v i)
    have hu : Orthonormal ℝ (H1Mass K.region ∘ u) := hv
    refine ⟨u,hu,?_⟩
    intro a
    have hM : ‖H1Mass K.region (∑ i,a i•u i)‖^2=∑ i,(a i)^2 := by
      rw [map_sum]
      simp_rw [map_smul]
      exact endo_ortho_sum_norm hu a
    have H : L (∑ i,a i•u i)=∑ i,a i•v i := by simp [u]
    have hN := robin_energy_equiv_norm K hβ (∑ i,a i•u i)
    change ‖L (∑ i,a i•u i)‖^2=_ at hN
    rw [H,hM] at hN
    linarith [h a]
#print axioms robin_energy_equiv_norm
#print axioms robin_physical_trial_iff_energy
end RobinFull
