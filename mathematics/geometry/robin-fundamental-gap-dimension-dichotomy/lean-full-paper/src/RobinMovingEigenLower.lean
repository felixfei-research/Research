import RobinTrialH1Bound
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem moving_eigenvalue_lower (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    (hD : ∀ᵐ z ∂BulkMeasure A.carrier,Tendsto (fun n=>ambientIndicator (D n) z) atTop (𝓝 (ambientIndicator K z)))
    (hInside : ∀ C : Set (Point dim),IsCompact C→C⊆K.carrier→∀ᶠ n in atTop,C⊆(D n).carrier)
    {c : Point dim} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier) (hb₀ : ball c r⊆K.carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R) (hRadius₀ : ∀ z∈K.carrier,‖z-c‖≤R)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    {β : ℕ→ℝ} {b E : ℝ} (hβ : Tendsto β atTop (𝓝 b)) (hβ0 : ∀ n,0≤β n) (hb0 : 0≤b)
    (k : ℕ) (hE : ∀ n,robinEigenvalue (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion dim) (β n) k≤E) :
    robinEigenvalue (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion dim) b k≤E := by
  let C (n : ℕ) : CenteredRegion dim := ⟨D n,c,hb n (mem_ball_self hr)⟩
  let C₀ : CenteredRegion dim := ⟨K,c,hb₀ (mem_ball_self hr)⟩
  have hE0 : 0≤E := (robin_eigenvalue_nonnegative (C 0) (hβ0 0) k).trans (hE 0)
  have H (n : ℕ) : RobinPhysicalTrial (C n) (β n) E (k+1) :=
    (robin_physical_trial_iff (C n) (hβ0 n) k hE0).2 (hE n)
  choose u hu hq using H
  have hM (n : ℕ) (i : Fin (k+1)) : ‖u n i‖≤1+E :=
    robin_trial_H1_bound (C n) (hβ0 n) hE0 (u n) (hu n) (hq n) i
  have hTrial := moving_trial_lower A D K hDA hKA hD hInside hr hR hb hb₀ hRadius hRadius₀ h hβ u (1+E) hM hu hq
  exact (robin_physical_trial_iff C₀ hb0 k hE0).1 hTrial
#print axioms moving_eigenvalue_lower
end RobinFull
