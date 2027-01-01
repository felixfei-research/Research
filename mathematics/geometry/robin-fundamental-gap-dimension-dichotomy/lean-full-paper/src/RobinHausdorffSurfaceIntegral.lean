import RobinSurfaceRealIntegral
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 1000000
theorem hausdorff_surface_integral_continuous (D : ℕ→Region dim) (K : Region dim) {c : Point dim} {r R : ℝ}
    (hr : 0<r) (hR : 0≤R)
    (hb : ∀ n,ball c r⊆(D n).carrier) (hb₀ : ball c r⊆K.carrier)
    (hRadius : ∀ n z,z∈(D n).carrier→‖z-c‖≤R) (hRadius₀ : ∀ z∈K.carrier,‖z-c‖≤R)
    (h : Tendsto (fun n=>hausdorffDist (closure (D n).carrier) (closure K.carrier)) atTop (𝓝 0))
    (f : Point dim→ℝ) (hf : Continuous f) :
    Tendsto (fun n=>∫ z,f z ∂surfaceMeasure (⟨D n,c,hb n (mem_ball_self hr)⟩ : CenteredRegion dim))
      atTop (𝓝 (∫ z,f z ∂surfaceMeasure (⟨K,c,hb₀ (mem_ball_self hr)⟩ : CenteredRegion dim))) := by
  let D' (n : ℕ) : CenteredRegion dim := ⟨D n,c,hb n (mem_ball_self hr)⟩
  let K' : CenteredRegion dim := ⟨K,c,hb₀ (mem_ball_self hr)⟩
  have hc := hb₀ (mem_ball_self hr)
  have hcn (n : ℕ) := hb n (mem_ball_self hr)
  let F (n : ℕ) (θ : Sphere dim) := radialSurfaceWeight (D n) c θ*f (radialBoundary (D n) c θ)
  let G (θ : Sphere dim) := radialSurfaceWeight K c θ*f (radialBoundary K c θ)
  obtain ⟨B,hB⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hf.continuousOn
  let M := max B 0
  let C := R^dim*r⁻¹
  have hC : 0≤C := by dsimp [C];positivity
  have Hm (n : ℕ) : AEStronglyMeasurable (F n) (sphereMeasure dim) :=
    ((radial_surface_weight_measurable (D n) (hcn n)).mul
      (hf.comp (radial_boundary_continuous (D n) (hcn n))).measurable).aestronglyMeasurable
  have HB (n : ℕ) (θ : Sphere dim) : ‖F n θ‖≤C*M := by
    have hW := radial_surface_weight_uniform_ball (D n) hr (hb n) hR (hRadius n) θ
    have hClosed : closure (D n).carrier⊆closedBall c R :=
      closure_minimal (fun z hz=>by rw [mem_closedBall,dist_eq_norm];exact hRadius n z hz) isClosed_closedBall
    have hB' : ‖f (radialBoundary (D n) c θ)‖≤M :=
      (hB _ (hClosed (frontier_subset_closure (radial_boundary_mem (D n) (hcn n) θ)))).trans (le_max_left _ _)
    rw [show F n θ=radialSurfaceWeight (D n) c θ*f (radialBoundary (D n) c θ) from rfl,norm_mul,
      Real.norm_eq_abs,abs_of_nonneg hW.1]
    exact mul_le_mul hW.2 hB' (norm_nonneg _) hC
  have HL : ∀ᵐ θ ∂sphereMeasure dim,Tendsto (fun n=>F n θ) atTop (𝓝 (G θ)) := by
    filter_upwards [hausdorff_surface_weight_ae D K hc hcn h] with θ hθ
    exact hθ.mul (hf.continuousAt.tendsto.comp (hausdorff_radial_boundary_tendsto D K hc hcn h θ))
  have H := tendsto_integral_of_dominated_convergence (μ:=sphereMeasure dim) (F:=F) (f:=G)
    (fun _=>C*M) Hm (integrable_const _) (fun n=>ae_of_all _ (HB n)) HL
  have he (n : ℕ) : (∫ z,f z ∂surfaceMeasure (D' n))=∫ θ,F n θ ∂sphereMeasure dim :=
    radial_surface_real_integral (D' n) f hf.measurable
  have he₀ : (∫ z,f z ∂surfaceMeasure K')=∫ θ,G θ ∂sphereMeasure dim :=
    radial_surface_real_integral K' f hf.measurable
  change Tendsto (fun n=>∫ z,f z ∂surfaceMeasure (D' n)) atTop (𝓝 (∫ z,f z ∂surfaceMeasure K'))
  simpa only [←he,←he₀] using H
#print axioms hausdorff_surface_integral_continuous
end RobinFull
