import RobinPolarVolume
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Measurable

noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ}

theorem gauge_diff_of_radial_diff (D : Region dim) (c x : Point dim) {r : ℝ} (hr : 0<r)
    (h : DifferentiableAt ℝ (radialGauge D c) (r • x)) :
    DifferentiableAt ℝ (radialGauge D c) x := by
  have hS : DifferentiableAt ℝ (fun z : Point dim => r • z) x :=
    differentiableAt_id.const_smul r
  have H := (h.comp x hS).const_smul r⁻¹
  have he : (fun z : Point dim => r⁻¹ • radialGauge D c (r • z)) = radialGauge D c := by
    funext z
    rw [smul_eq_mul,radial_gauge_smul D c hr.le,←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul]
  change DifferentiableAt ℝ (fun z : Point dim => r⁻¹ • radialGauge D c (r • z)) x at H
  rwa [he] at H

theorem gauge_euler (D : Region dim) (c x : Point dim)
    (h : DifferentiableAt ℝ (radialGauge D c) x) :
    fderiv ℝ (radialGauge D c) x x = radialGauge D c x := by
  have hx : HasDerivAt (fun r : ℝ => r • x) x 1 := by simpa only [id_eq,one_smul] using (hasDerivAt_id (1:ℝ)).smul_const x
  have hx0 : (1:ℝ) • x = x := one_smul ℝ x
  have H := (show HasFDerivAt (radialGauge D c) (fderiv ℝ (radialGauge D c) x) ((1:ℝ) • x) by simpa only [one_smul] using h.hasFDerivAt).comp_hasDerivAt 1 hx
  simp only [id_eq,one_smul] at H
  have hE : (fun r : ℝ => radialGauge D c (r • x)) =ᶠ[𝓝 (1:ℝ)]
      fun r => r*radialGauge D c x := by
    filter_upwards [eventually_gt_nhds (show (0:ℝ)<1 by norm_num)] with r hr
    exact radial_gauge_smul D c hr.le x
  have h' := ((hasDerivAt_id (1:ℝ)).mul_const (radialGauge D c x)).congr_of_eventuallyEq hE
  have a := H.deriv
  have b := h'.deriv
  exact a.symm.trans (by simpa using b)

theorem radial_gauge_deriv_uniform (D : Region dim) {c : Point dim} (hc : c∈D.carrier) :
    ∃ C : ℝ, 0≤C ∧ ∀ x : Point dim, ‖fderiv ℝ (radialGauge D c) x‖ ≤ C := by
  obtain ⟨C,hC⟩ := radial_gauge_lipschitz D hc
  exact ⟨C,C.coe_nonneg,fun x => norm_fderiv_le_of_lipschitz ℝ hC⟩

theorem radial_gauge_deriv_measurable (D : Region dim) (c : Point dim) :
    Measurable (fun θ : Sphere dim => ‖fderiv ℝ (radialGauge D c) θ.val‖) :=
  measurable_norm.comp ((measurable_fderiv ℝ _).comp measurable_subtype_coe)

#print axioms gauge_diff_of_radial_diff
#print axioms gauge_euler
#print axioms radial_gauge_deriv_uniform
end RobinFull
