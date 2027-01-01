import RobinGaugeOperatorConvergence
import RobinUniformGaugeBounds
import RobinRadialSurfaceDensity
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 800000
theorem hausdorff_surface_weight_ae (D : ℕ→Region dim) (K : Region dim) {c : Point dim}
    (hc : c∈K.carrier) (hcn : ∀ n,c∈(D n).carrier)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0)) :
    ∀ᵐ θ : Sphere dim ∂sphereMeasure dim,
      Tendsto (fun n=>radialSurfaceWeight (D n) c θ) atTop (𝓝 (radialSurfaceWeight K c θ)) := by
  have hAll : ∀ᵐ θ : Sphere dim ∂sphereMeasure dim,∀ n,DifferentiableAt ℝ (radialGauge (D n) c) θ.val := by
    rw [ae_all_iff]
    intro n
    exact gauge_sphere_ae_diff (D n) (hcn n)
  filter_upwards [gauge_sphere_ae_diff K hc,hAll] with θ hK hN
  have hG := hausdorff_gauge_fderiv D K hc hcn h θ.val hK hN
  have hR := hausdorff_radial_radius_tendsto D K hc hcn h θ
  exact (hR.pow dim).mul hG.norm

theorem hausdorff_radial_boundary_tendsto (D : ℕ→Region dim) (K : Region dim) {c : Point dim}
    (hc : c∈K.carrier) (hcn : ∀ n,c∈(D n).carrier)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    (θ : Sphere dim) :
    Tendsto (fun n=>radialBoundary (D n) c θ) atTop (𝓝 (radialBoundary K c θ)) :=
  tendsto_const_nhds.add ((hausdorff_radial_radius_tendsto D K hc hcn h θ).smul tendsto_const_nhds)

theorem radial_surface_weight_uniform_ball (K : Region dim) {c : Point dim} {r R : ℝ} (hr : 0<r)
    (hb : ball c r⊆K.carrier) (hR : 0≤R) (hRadius : ∀ z∈K.carrier,‖z-c‖≤R) (θ : Sphere dim) :
    0≤radialSurfaceWeight K c θ ∧ radialSurfaceWeight K c θ≤R^dim*r⁻¹ := by
  have hc := hb (mem_ball_self hr)
  refine ⟨mul_nonneg (pow_nonneg (radial_radius_pos K hc θ).le _) (norm_nonneg _),?_⟩
  unfold radialSurfaceWeight
  exact mul_le_mul (pow_le_pow_left₀ (radial_radius_pos K hc θ).le (radial_radius_uniform_upper K hc hRadius θ) _)
    (radial_gauge_deriv_uniform_ball K hr hb θ.val) (norm_nonneg _) (pow_nonneg hR _)
#print axioms hausdorff_surface_weight_ae
#print axioms hausdorff_radial_boundary_tendsto
#print axioms radial_surface_weight_uniform_ball
end RobinFull
