import RobinRegionScale
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]

theorem scaled_surface_weight (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) :
    ∀ᵐ θ : Sphere dim ∂sphereMeasure dim,
      radialSurfaceWeight (scaledRegion K.region a ha) (a•K.center) θ =
        a^(dim-1)*radialSurfaceWeight K.region K.center θ := by
  filter_upwards [gauge_sphere_ae_diff K.region K.inside] with θ hθ
  unfold radialSurfaceWeight
  rw [scaled_radial_radius,scaled_radial_fderiv K a ha θ.val hθ,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr ha),mul_pow]
  have H : a^dim*a⁻¹=a^(dim-1) := by
    rw [show dim=(dim-1)+1 by omega,pow_succ,mul_assoc,mul_inv_cancel₀ ha.ne',mul_one]
    congr 1
  linear_combination (radialRadius K.region K.center θ^dim*‖fderiv ℝ (radialGauge K.region K.center) θ.val‖)*H

theorem scaled_surface_lintegral (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim)
    (f : Point dim→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x,f x ∂surfaceMeasure (scaledCentered K a ha)) =
      ENNReal.ofReal (a^(dim-1))*∫⁻ x,f (a•x) ∂surfaceMeasure K := by
  rw [radial_surface_integral _ (scaledCentered K a ha).inside _ hf,
    radial_surface_integral K.region K.inside (fun x=>f (a•x)) (hf.comp (by fun_prop))]
  rw [←lintegral_const_mul]
  · apply lintegral_congr_ae
    filter_upwards [scaled_surface_weight K a ha hd] with θ hθ
    change ENNReal.ofReal (radialSurfaceWeight (scaledRegion K.region a ha) (a•K.center) θ)*
      f (radialBoundary (scaledRegion K.region a ha) (a•K.center) θ)=_
    rw [hθ,scaled_radial_boundary,ENNReal.ofReal_mul (pow_nonneg ha.le _),mul_assoc]
  · exact (ENNReal.measurable_ofReal.comp (radial_surface_weight_measurable K.region K.inside)).mul
      (hf.comp ((radial_boundary_continuous K.region K.inside).const_smul a).measurable)

#print axioms scaled_surface_weight
#print axioms scaled_surface_lintegral
end RobinFull
