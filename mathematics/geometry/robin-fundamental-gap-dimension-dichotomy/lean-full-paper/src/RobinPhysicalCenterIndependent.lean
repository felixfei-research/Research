import RobinAlignedPhysicalFiberLower
import RobinPlanarRigidInverse
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 850000
theorem robin_trace_norm_center_independent (K : Region dim) {c d : Point dim} (hc : c∈K.carrier) (hd : d∈K.carrier)
    (hn : 0<dim) (u : H1 K) :
    ‖H1Trace (⟨K,c,hc⟩ : CenteredRegion dim) u‖^2=‖H1Trace (⟨K,d,hd⟩ : CenteredRegion dim) u‖^2 := by
  let C:CenteredRegion dim:=⟨K,c,hc⟩
  let D:CenteredRegion dim:=⟨K,d,hd⟩
  obtain ⟨f,hf,h⟩:=H1_smooth_dense_sequence K u
  let v:=fun n=>H1SmoothValue K (f n) (hf n)
  apply tendsto_nhds_unique
    ((((H1Trace C).continuous.continuousAt.tendsto).comp h).norm.pow 2)
  have HH:=(((H1Trace D).continuous.continuousAt.tendsto).comp h).norm.pow 2
  have he : (fun n=>‖H1Trace C (v n)‖^2)=(fun n=>‖H1Trace D (v n)‖^2) := by
    funext n
    change ‖H1Trace C (H1SmoothValue C.region (f n) (hf n))‖^2=‖H1Trace D (H1SmoothValue D.region (f n) (hf n))‖^2
    rw [smooth_H1_trace_norm_sq,smooth_H1_trace_norm_sq]
    change (∫ z,f n z^2 ∂radialSurface K c)=∫ z,f n z^2 ∂radialSurface K d
    rw [radial_surface_center_independent K hc hd hn]
  change Tendsto (fun n=>‖H1Trace D (v n)‖^2) atTop (𝓝 (‖H1Trace D u‖^2)) at HH
  rw [←he] at HH
  exact HH
theorem robin_Q_center_independent (K : Region dim) {c d : Point dim} (hc : c∈K.carrier) (hd : d∈K.carrier)
    (hn : 0<dim) (β : ℝ) (u : H1 K) :
    robinActualQ (⟨K,c,hc⟩ : CenteredRegion dim) β u=robinActualQ (⟨K,d,hd⟩ : CenteredRegion dim) β u := by
  unfold robinActualQ
  rw [robin_trace_norm_center_independent K hc hd hn u]
theorem robin_eigen_center_independent (K : Region dim) {c d : Point dim} (hc : c∈K.carrier) (hd : d∈K.carrier)
    (hn : 0<dim) {β : ℝ} (hβ : 0≤β) (k : ℕ) :
    robinEigenvalue (⟨K,c,hc⟩ : CenteredRegion dim) β k=robinEigenvalue (⟨K,d,hd⟩ : CenteredRegion dim) β k := by
  let C:CenteredRegion dim:=⟨K,c,hc⟩
  let D:CenteredRegion dim:=⟨K,d,hd⟩
  have hT (E : ℝ) : RobinPhysicalTrial C β E (k+1) ↔ RobinPhysicalTrial D β E (k+1) := by
    unfold RobinPhysicalTrial
    constructor
    · rintro ⟨u,hu,h⟩
      exact ⟨u,hu,fun a=>by rw [←robin_Q_center_independent K hc hd hn β]; exact h a⟩
    · rintro ⟨u,hu,h⟩
      exact ⟨u,hu,fun a=>by rw [robin_Q_center_independent K hc hd hn β]; exact h a⟩
  have hC := robin_eigenvalue_nonnegative C hβ k
  have hD := robin_eigenvalue_nonnegative D hβ k
  apply le_antisymm
  · apply (robin_physical_trial_iff C hβ k hD).mp
    exact (hT _).mpr ((robin_physical_trial_iff D hβ k hD).mpr le_rfl)
  · apply (robin_physical_trial_iff D hβ k hC).mp
    exact (hT _).mp ((robin_physical_trial_iff C hβ k hC).mpr le_rfl)
#print axioms robin_trace_norm_center_independent
#print axioms robin_Q_center_independent
#print axioms robin_eigen_center_independent
end RobinFull
