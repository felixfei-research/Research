import RobinSupportingNormal
import RobinRadialSurfaceFinite
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2000000

def outwardCovector (K : Region dim) (c x : Point dim) : Point dim →L[ℝ] ℝ :=
  ‖fderiv ℝ (radialGauge K c) (x-c)‖⁻¹ • fderiv ℝ (radialGauge K c) (x-c)

theorem outward_covector_measurable (K : Region dim) (c : Point dim) :
    Measurable (outwardCovector K c) := by
  unfold outwardCovector
  have h : Measurable (fun x : Point dim=>fderiv ℝ (radialGauge K c) (x-c)):=
    (measurable_fderiv ℝ _).comp (by fun_prop)
  exact h.norm.inv.smul h

theorem surface_covector_radial (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (θ : Sphere dim) (hθ : DifferentiableAt ℝ (radialGauge K c) θ.val) :
    outwardCovector K c (radialBoundary K c θ) =
      ‖fderiv ℝ (radialGauge K c) θ.val‖⁻¹ • fderiv ℝ (radialGauge K c) θ.val := by
  unfold outwardCovector radialBoundary
  rw [add_sub_cancel_left,gauge_fderiv_scale K c θ.val (radial_radius_pos K hc θ) hθ]

theorem surface_covector_norm_one (K : Region dim) {c : Point dim} (hc : c∈K.carrier) :
    ∀ᵐ x ∂radialSurface K c, ‖outwardCovector K c x‖=1 := by
  unfold radialSurface
  apply (ae_map_iff (radial_boundary_continuous K hc).measurable.aemeasurable
    (measurableSet_eq_fun (outward_covector_measurable K c).norm measurable_const)).2
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [gauge_sphere_ae_diff K hc,gauge_deriv_lower_ae K hc] with θ hθ hDG
  have hp : 0<‖fderiv ℝ (radialGauge K c) θ.val‖ :=
    (radial_gauge_pos K hc (sphere_nonzero θ)).trans_le hDG
  rw [surface_covector_radial K hc θ hθ,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']

theorem surface_covector_supports (K : Region dim) {c : Point dim} (hc : c∈K.carrier) {y : Point dim}
    (hy : y∈closure K.carrier) :
    ∀ᵐ x ∂radialSurface K c, outwardCovector K c x (y-x)≤0 := by
  unfold radialSurface
  have hm : Measurable (fun x=>outwardCovector K c x (y-x)) := by
    exact (show Continuous (fun p : (Point dim→L[ℝ]ℝ) × Point dim=>p.1 p.2) from continuous_fst.clm_apply continuous_snd).measurable.comp ((outward_covector_measurable K c).prodMk (by fun_prop))
  apply (ae_map_iff (radial_boundary_continuous K hc).measurable.aemeasurable
    (measurableSet_le hm measurable_const)).2
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [gauge_sphere_ae_diff K hc] with θ hθ
  rw [surface_covector_radial K hc θ hθ,ContinuousLinearMap.smul_apply,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg _))
    (gauge_normal_supports_boundary K hc θ hθ hy)

theorem radial_surface_green_literal (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (hd : 0<dim) (v : Point dim) {φ : Point dim→ℝ} {C : ℝ≥0}
    (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hD : Integrable (fun x=>lineDeriv ℝ φ x v)) :
    (∫ x in K.carrier,lineDeriv ℝ φ x v) =
     ∫ x, outwardCovector K c x v * φ x ∂radialSurface K c := by
  rw [physical_gauss_green_radial K hc hd v hφ hφc hD]
  have hm : Measurable (fun x=>outwardCovector K c x v * φ x) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp (outward_covector_measurable K c)).mul hφ.continuous.measurable
  unfold radialSurface
  rw [integral_map (radial_boundary_continuous K hc).measurable.aemeasurable hm.aestronglyMeasurable]
  have hW : Measurable (fun θ : Sphere dim=>ENNReal.ofReal (radialSurfaceWeight K c θ)) := ENNReal.measurable_ofReal.comp (radial_surface_weight_measurable K hc)
  rw [integral_withDensity_eq_integral_toReal_smul (μ:=sphereMeasure dim) hW
    (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [gauge_sphere_ae_diff K hc,gauge_deriv_lower_ae K hc] with θ hθ hDG
  have hp : 0<‖fderiv ℝ (radialGauge K c) θ.val‖ :=
    (radial_gauge_pos K hc (sphere_nonzero θ)).trans_le hDG
  rw [ENNReal.toReal_ofReal (show 0≤radialSurfaceWeight K c θ from mul_nonneg (pow_nonneg (radial_radius_pos K hc θ).le _) (norm_nonneg _)),surface_covector_radial K hc θ hθ,
    ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,radialSurfaceWeight]
  field_simp

#print axioms surface_covector_norm_one
#print axioms surface_covector_supports
#print axioms radial_surface_green_literal
end RobinFull
