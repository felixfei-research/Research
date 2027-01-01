import RobinInteriorWeakHelmholtz
import RobinGenericSpectral
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open EndoConnected
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 900000
abbrev robinDirichletSpace (K : CenteredRegion dim) : Submodule ℝ (H1 K.region) := LinearMap.ker (H1Trace K)
instance robinDirichletInner (K : CenteredRegion dim) : InnerProductSpace ℝ (robinDirichletSpace K) :=
  Submodule.innerProductSpace (𝕜:=ℝ) (E:=H1 K.region) (robinDirichletSpace K)
instance robinDirichletComplete (K : CenteredRegion dim) : CompleteSpace (robinDirichletSpace K) :=
  (ContinuousLinearMap.isClosed_ker (H1Trace K)).completeSpace_coe
def robinDirichletMass (K : CenteredRegion dim) : robinDirichletSpace K→L[ℝ]BulkL2 K.region.carrier :=
  (H1Mass K.region).comp (robinDirichletSpace K).subtypeL
theorem robin_dirichlet_mass_injective (K : CenteredRegion dim) : Function.Injective (robinDirichletMass K) :=
  (actual_H1_mass_injective K.region).comp Subtype.val_injective
theorem robin_dirichlet_mass_compact (K : CenteredRegion dim) :
    EndoSequentialCompactLinear (E:=robinDirichletSpace K) (F:=BulkL2 K.region.carrier) (robinDirichletMass K) := by
  intro u hu
  obtain ⟨M,hM⟩:=hu
  obtain ⟨v,φ,hφ,hv,h,hw⟩:=H1_physical_rellich K.region (fun n=>(u n).val) M hM
  exact ⟨H1Mass K.region v,φ,hφ,h⟩
theorem robin_dirichlet_infinite (K : CenteredRegion dim) : ¬FiniteDimensional ℝ (robinDirichletSpace K) := by
  intro hfin
  letI : FiniteDimensional ℝ (robinDirichletSpace K):=hfin
  obtain ⟨c,hc⟩:=K.region.nonempty
  obtain ⟨r,hr,hBall⟩:=Metric.isOpen_iff.mp K.region.open_carrier c hc
  obtain ⟨e,he⟩:=(NormedSpace.sphere_nonempty.mpr (by norm_num : (0:ℝ)≤1) : (sphere (0:Point dim) 1).Nonempty)
  have he' : ‖e‖=1:=by simpa [Metric.mem_sphere,dist_eq_norm] using he
  let N := Module.finrank ℝ (robinDirichletSpace K)+1
  let V : Fin N → robinDirichletSpace K := fun i=>⟨H1SmoothValue K.region (robinBump c e r hr i) (robinBump c e r hr i).contDiff,
    interior_smooth_trace_zero K (robinBump c e r hr i).contDiff (robin_bump_support K.region he' hr hBall i)⟩
  have hV : LinearIndependent ℝ V := by
    apply LinearIndependent.of_comp (robinDirichletSpace K).subtype
    exact H1_bump_independent K.region he' hr hBall N
  have H:=hV.fintype_card_le_finrank
  simp only [Fintype.card_fin,N] at H
  omega
def robinDirichletPrefix (K : CenteredRegion dim) (N : ℕ) : EndoEigenPrefix (E:=robinDirichletSpace K) (F:=BulkL2 K.region.carrier) (robinDirichletMass K) N :=
  compactEigenPrefix _ (robin_dirichlet_mass_injective K) (robin_dirichlet_mass_compact K) (robin_dirichlet_infinite K) N
def robinDirichletEigenvalue (K : CenteredRegion dim) (k : ℕ) : ℝ :=
  ((robinDirichletPrefix K (k+1)).μ (Fin.last k))⁻¹-1
theorem robin_dirichlet_energy_trial_iff (K : CenteredRegion dim) (k : ℕ) {E : ℝ} (hE : 0≤E) :
    EndoMassTrial (H:=robinDirichletSpace K) (F:=BulkL2 K.region.carrier) (robinDirichletMass K) E (k+1) ↔ robinDirichletEigenvalue K k≤E :=
  prefix_energy_trial_iff k (robinDirichletPrefix K (k+1)) hE
#print axioms robin_dirichlet_mass_injective
#print axioms robin_dirichlet_mass_compact
#print axioms robin_dirichlet_infinite
#print axioms robin_dirichlet_energy_trial_iff
end RobinFull
