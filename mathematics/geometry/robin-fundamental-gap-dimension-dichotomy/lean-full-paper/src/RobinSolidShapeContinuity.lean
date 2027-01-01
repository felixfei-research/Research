import RobinMovingEigenConvergence
import RobinHausdorffIndicator
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap Metric
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 800000
theorem robin_solid_shape_eigenvalue_continuity (A : Region dim) (D : ℕ→Region dim) (K : Region dim)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    {c : Point dim} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier) (hb₀ : ball c r⊆K.carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R) (hRadius₀ : ∀ z∈K.carrier,‖z-c‖≤R)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    {β : ℕ→ℝ} {b : ℝ} (hβ : Tendsto β atTop (𝓝 b)) (hβ0 : ∀ n,0≤β n) (hb0 : 0≤b)
    (k : ℕ) :
    Tendsto (fun n=>robinEigenvalue (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion dim) (β n) k) atTop
      (𝓝 (robinEigenvalue (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion dim) b k)) :=
  moving_eigenvalue_converges A D K hDA hKA (region_hausdorff_indicator A D K h)
    (region_hausdorff_compact_inside D K h) hr hR hb hb₀ hRadius hRadius₀ h hβ hβ0 hb0 k
#print axioms robin_solid_shape_eigenvalue_continuity
end RobinFull
