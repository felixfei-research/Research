import RobinHausdorffSurfaceWeight
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 600000
theorem radial_surface_real_integral (K : CenteredRegion dim) (f : Point dim→ℝ) (hf : Measurable f) :
    (∫ z,f z ∂surfaceMeasure K)=∫ θ, radialSurfaceWeight K.region K.center θ*f (radialBoundary K.region K.center θ) ∂sphereMeasure dim := by
  unfold surfaceMeasure radialSurface
  rw [integral_map (radial_boundary_continuous K.region K.inside).measurable.aemeasurable hf.aestronglyMeasurable]
  let W : Sphere dim→ℝ≥0∞ := fun θ=>ENNReal.ofReal (radialSurfaceWeight K.region K.center θ)
  let g : Sphere dim→ℝ := fun θ=>f (radialBoundary K.region K.center θ)
  have hm : Measurable W := ENNReal.measurable_ofReal.comp (radial_surface_weight_measurable K.region K.inside)
  have hfin : ∀ᵐ θ ∂sphereMeasure dim,W θ<⊤ := ae_of_all _ fun _=>ENNReal.ofReal_lt_top
  change (∫ θ,g θ ∂(sphereMeasure dim).withDensity W)=_
  rw [integral_withDensity_eq_integral_toReal_smul hm hfin g]
  apply integral_congr_ae
  exact ae_of_all _ fun θ=>by
    dsimp [W,g]
    have hW : 0≤radialSurfaceWeight K.region K.center θ :=
      mul_nonneg (pow_nonneg (radial_radius_pos K.region K.inside θ).le _) (norm_nonneg _)
    rw [ENNReal.toReal_ofReal hW]
#print axioms radial_surface_real_integral
end RobinFull
