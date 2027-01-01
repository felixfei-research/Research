import RobinIntrinsicSurfaceUnique
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology ContDiff
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]

theorem smooth_test_lineDeriv_integrable {φ : Point dim→ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hC : HasCompactSupport φ) (v : Point dim) :
    Integrable (fun x=>lineDeriv ℝ φ x v) := by
  have hEq : (fun x=>lineDeriv ℝ φ x v)=fun x=>fderiv ℝ φ x v := by
    funext x
    exact (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
  rw [hEq]
  exact (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hC.fderiv_apply ℝ v))

theorem smooth_surface_gauss_green (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (hd : 0<dim) (v : Point dim) {φ : Point dim→ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hC : HasCompactSupport φ) :
    (∫ x in K.carrier,lineDeriv ℝ φ x v) =
     ∫ x, φ x*outwardCovector K c x v ∂radialSurface K c := by
  obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hC hφ (by simp)
  rw [radial_surface_green_literal K hc hd v hL hC (smooth_test_lineDeriv_integrable hφ hC v)]
  apply integral_congr_ae
  exact ae_of_all _ fun x=>mul_comm _ _

/-- Intrinsic Gauss-Green characterization, with no choice of radial center
on the surface measure. In particular any usual chart area measure with
its outward unit normal satisfying the classical Green formula is the same
measure, not an extra coefficient in the Robin form. -/
theorem radial_surface_intrinsic_unique (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (hd : 0<dim) (μ : Measure (Point dim)) [IsFiniteMeasure μ]
    (N : Point dim→(Point dim→L[ℝ]ℝ)) (hm : Measurable N)
    (hN : ∀ᵐ x ∂μ,‖N x‖=1)
    (hGreen : ∀ (φ : Point dim→ℝ),ContDiff ℝ ∞ φ→HasCompactSupport φ→
      ∀ v : Point dim, (∫ x in K.carrier,lineDeriv ℝ φ x v) = ∫ x,φ x*N x v ∂μ) :
    radialSurface K c=μ := by
  letI : IsFiniteMeasure (radialSurface K c) := radial_surface_finite K hc
  apply finite_unit_normal_measure_unique _ _ (outwardCovector K c) N
    (outward_covector_measurable K c) hm (surface_covector_norm_one K hc) hN
  intro φ hφ hC v
  exact (smooth_surface_gauss_green K hc hd v hφ hC).symm.trans (hGreen φ hφ hC v)

theorem radial_surface_center_independent (K : Region dim) {c d : Point dim}
    (hc : c∈K.carrier) (hd : d∈K.carrier) (hn : 0<dim) :
    radialSurface K c=radialSurface K d := by
  letI : IsFiniteMeasure (radialSurface K d) := radial_surface_finite K hd
  exact radial_surface_intrinsic_unique K hc hn _ (outwardCovector K d)
    (outward_covector_measurable K d) (surface_covector_norm_one K hd)
    (fun φ hφ hC v=>smooth_surface_gauss_green K hd hn v hφ hC)

#print axioms smooth_surface_gauss_green
#print axioms radial_surface_intrinsic_unique
#print axioms radial_surface_center_independent
end RobinFull
