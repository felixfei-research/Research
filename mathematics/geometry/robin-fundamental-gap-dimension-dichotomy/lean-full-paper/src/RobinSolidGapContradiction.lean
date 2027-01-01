import RobinPlanarScaleNormalize
import RobinSolidShapeContinuity
import RobinMovingDirichletConvergence
import RobinDirichletActualGap
import RobinEigenPrefixFirst
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
set_option maxHeartbeats 950000
theorem robin_solid_gap_not_zero_finite (A : Region 2) (D : ℕ→Region 2) (K : Region 2)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    {c : Point 2} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier) (hb₀ : ball c r⊆K.carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R) (hRadius₀ : ∀ z∈K.carrier,‖z-c‖≤R)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    {β : ℕ→ℝ} {b : ℝ} (hβ : Tendsto β atTop (𝓝 b)) (hβ0 : ∀ n,0≤β n)
    (hGap : Tendsto (fun n=>robinEigenvalue (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion 2) (β n) 1-
      robinEigenvalue (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion 2) (β n) 0) atTop (𝓝 0)) : False := by
  have hb0 : 0≤b:=ge_of_tendsto hβ (show ∀ᶠ n in (atTop : Filter ℕ),0≤β n from Eventually.of_forall hβ0)
  have H (k : ℕ):=robin_solid_shape_eigenvalue_continuity A D K hDA hKA hr hR hb hb₀ hRadius hRadius₀ h hβ hβ0 hb0 k
  have he:=tendsto_nhds_unique hGap ((H 1).sub (H 0))
  have hP:=robin_planar_strict_actual_gap (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion 2) hb0
  linarith
theorem robin_solid_gap_not_zero_infty (A : Region 2) (D : ℕ→Region 2) (K : Region 2)
    (hDA : ∀ n,(D n).carrier⊆A.carrier) (hKA : K.carrier⊆A.carrier)
    {c : Point 2} {r R : ℝ} (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier) (hb₀ : ball c r⊆K.carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R) (hRadius₀ : ∀ z∈K.carrier,‖z-c‖≤R)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    {β : ℕ→ℝ} (hβ : Tendsto β atTop atTop) (hβ0 : ∀ n,0≤β n)
    (hGap : Tendsto (fun n=>robinEigenvalue (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion 2) (β n) 1-
      robinEigenvalue (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion 2) (β n) 0) atTop (𝓝 0)) : False := by
  have H (k : ℕ):=moving_dirichlet_eigenvalue_converges A D K (by norm_num) hDA hKA
    (region_hausdorff_indicator A D K h) (region_hausdorff_compact_inside D K h) hr hR hb hb₀ hRadius hRadius₀ h hβ hβ0 k
  have he:=tendsto_nhds_unique hGap ((H 1).sub (H 0))
  have hP:=robin_planar_dirichlet_actual_gap (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion 2)
  linarith
#print axioms robin_solid_gap_not_zero_finite
#print axioms robin_solid_gap_not_zero_infty
end RobinFull
