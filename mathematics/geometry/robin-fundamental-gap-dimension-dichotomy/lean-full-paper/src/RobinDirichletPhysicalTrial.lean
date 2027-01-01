import RobinDirichletAbsolute
import RobinPhysicalEigenMinmax
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 300000
def RobinDirichletTrial (K : CenteredRegion dim) (E : ℝ) (N : ℕ) : Prop :=
  ∃ u : Fin N→H1 K.region,Orthonormal ℝ (H1Mass K.region∘u) ∧
    (∀ i,H1Trace K (u i)=0) ∧
    ∀ a : Fin N→ℝ,robinActualQ K 0 (∑ i,a i•u i)≤E*(∑ i,(a i)^2)
theorem robin_dirichlet_trial_iff_energy (K : CenteredRegion dim) (E : ℝ) (N : ℕ) :
    RobinDirichletTrial K E N ↔ EndoMassTrial (H:=robinDirichletSpace K) (F:=BulkL2 K.region.carrier) (robinDirichletMass K) E N := by
  constructor
  · rintro ⟨u,hu,ht,hq⟩
    let v : Fin N → robinDirichletSpace K:=fun i=>⟨u i,ht i⟩
    refine ⟨v,hu,?_⟩
    intro a
    have hM : ‖robinDirichletMass K (∑ i,a i•v i)‖^2=∑ i,(a i)^2 := by
      rw [map_sum]
      simp_rw [map_smul]
      exact endo_ortho_sum_norm (show Orthonormal ℝ (robinDirichletMass K∘v) from hu) a
    rw [robin_dirichlet_norm,hM]
    have H:=hq a
    change (∑ i : Fin dim,‖partialMap K.region.carrier i (∑ i,a i•u i).val‖^2)+0*‖H1Trace K (∑ i,a i•u i)‖^2≤_ at H
    rw [zero_mul,add_zero] at H
    have H' : (∑ i,a i•v i).val=∑ i,a i•u i := by
      change (robinDirichletSpace K).subtype (∑ i,a i•v i)=_
      rw [map_sum]; simp_rw [map_smul]; rfl
    rw [H']
    linarith
  · rintro ⟨v,hv,hq⟩
    let u : Fin N→H1 K.region:=fun i=>(v i).val
    refine ⟨u,hv,fun i=>(v i).property,?_⟩
    intro a
    have H:=hq a
    have hM : ‖robinDirichletMass K (∑ i,a i•v i)‖^2=∑ i,(a i)^2 := by
      rw [map_sum]
      simp_rw [map_smul]
      exact endo_ortho_sum_norm hv a
    rw [robin_dirichlet_norm,hM] at H
    have H' : (∑ i,a i•v i).val=∑ i,a i•u i := by
      change (robinDirichletSpace K).subtype (∑ i,a i•v i)=_
      rw [map_sum]; simp_rw [map_smul]; rfl
    rw [H'] at H
    unfold robinActualQ
    rw [zero_mul,add_zero]
    linarith
theorem robin_dirichlet_eigenvalue_nonnegative (K : CenteredRegion dim) (k : ℕ) :
    0≤robinDirichletEigenvalue K k := by
  let P:=robinDirichletPrefix K (k+1)
  have hμ:=P.pos (Fin.last k)
  have hle:=prefix_mu_le_one (H:=robinDirichletSpace K) (F:=BulkL2 K.region.carrier) (robin_dirichlet_mass_le K) P (Fin.last k)
  change 0≤(P.μ (Fin.last k))⁻¹-1
  exact sub_nonneg.mpr (by simpa only [inv_one] using (inv_le_inv₀ (show 0<(1:ℝ) by norm_num) hμ).2 hle)
theorem robin_dirichlet_trial_iff (K : CenteredRegion dim) (k : ℕ) {E : ℝ} (hE : 0≤E) :
    RobinDirichletTrial K E (k+1) ↔ robinDirichletEigenvalue K k≤E :=
  (robin_dirichlet_trial_iff_energy K E (k+1)).trans (robin_dirichlet_energy_trial_iff K k hE)
#print axioms robin_dirichlet_trial_iff_energy
#print axioms robin_dirichlet_eigenvalue_nonnegative
#print axioms robin_dirichlet_trial_iff
end RobinFull
