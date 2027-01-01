import RobinGaugeSphereAE

noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]

theorem radial_radius_bounds (K : Region dim) {c : Point dim} (hc : c∈K.carrier) :
    ∃ m M : ℝ, 0<m ∧ ∀ θ : Sphere dim, m≤radialRadius K c θ ∧ radialRadius K c θ≤M := by
  letI : CompactSpace (Sphere dim) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let θ₀ : Sphere dim := Classical.choice ((NormedSpace.sphere_nonempty.mpr (by norm_num : (0:ℝ)≤1) :
      (sphere (0:Point dim) 1).Nonempty).coe_sort)
  have hn : (univ : Set (Sphere dim)).Nonempty := ⟨θ₀,mem_univ _⟩
  obtain ⟨a,ha,hmin⟩ := isCompact_univ.exists_isMinOn hn (radial_radius_continuous K hc).continuousOn
  obtain ⟨b,hb,hmax⟩ := isCompact_univ.exists_isMaxOn hn (radial_radius_continuous K hc).continuousOn
  exact ⟨radialRadius K c a,radialRadius K c b,radial_radius_pos K hc a,
    fun θ=>⟨hmin (mem_univ θ),hmax (mem_univ θ)⟩⟩

theorem radial_boundary_continuous (K : Region dim) {c : Point dim} (hc : c∈K.carrier) :
    Continuous (radialBoundary K c) := by
  unfold radialBoundary
  exact continuous_const.add ((radial_radius_continuous K hc).smul continuous_subtype_val)

theorem gauge_deriv_lower_ae (K : Region dim) {c : Point dim} (hc : c∈K.carrier) :
    ∀ᵐ θ : Sphere dim ∂sphereMeasure dim, radialGauge K c θ.val ≤ ‖fderiv ℝ (radialGauge K c) θ.val‖ := by
  filter_upwards [gauge_sphere_ae_diff K hc] with θ hθ
  have H := (fderiv ℝ (radialGauge K c) θ.val).le_opNorm θ.val
  rw [gauge_euler K c θ.val hθ,sphere_norm θ,mul_one,Real.norm_eq_abs,
    abs_of_pos (radial_gauge_pos K hc (sphere_nonzero θ))] at H
  exact H

/-- Radial surface Jacobian. On a differentiability ray Euler homogeneity gives
the reciprocal normal cosine, with the exact (dim-1)-area scaling. -/
def radialSurfaceWeight (K : Region dim) (c : Point dim) (θ : Sphere dim) : ℝ :=
  radialRadius K c θ ^ dim * ‖fderiv ℝ (radialGauge K c) θ.val‖

theorem radial_surface_weight_measurable (K : Region dim) {c : Point dim} (hc : c∈K.carrier) :
    Measurable (radialSurfaceWeight K c) :=
  ((radial_radius_continuous K hc).measurable.pow_const _).mul (radial_gauge_deriv_measurable K c)

theorem radial_surface_weight_bounds (K : Region dim) {c : Point dim} (hc : c∈K.carrier) :
    ∃ C : ℝ, 0≤C ∧ ∀ θ : Sphere dim, 0≤radialSurfaceWeight K c θ ∧ radialSurfaceWeight K c θ≤C := by
  obtain ⟨m,M,hm,hR⟩ := radial_radius_bounds K hc
  obtain ⟨L,hL,hDer⟩ := radial_gauge_deriv_uniform K hc
  have hM : 0≤M := by
    let θ : Sphere dim := Classical.choice ((NormedSpace.sphere_nonempty.mpr (by norm_num : (0:ℝ)≤1) :
      (sphere (0:Point dim) 1).Nonempty).coe_sort)
    exact (hm.trans_le (hR θ).1).le.trans (hR θ).2
  refine ⟨M^dim*L,by positivity,fun θ=>⟨?_,?_⟩⟩
  · unfold radialSurfaceWeight
    exact mul_nonneg (pow_nonneg (radial_radius_pos K hc θ).le _) (norm_nonneg _)
  · unfold radialSurfaceWeight
    exact mul_le_mul (pow_le_pow_left₀ (radial_radius_pos K hc θ).le (hR θ).2 _)
      (hDer θ.val) (norm_nonneg _) (pow_nonneg hM _)

def radialSurface (K : Region dim) (c : Point dim) : Measure (Point dim) :=
  Measure.map (radialBoundary K c) ((sphereMeasure dim).withDensity (fun θ => ENNReal.ofReal (radialSurfaceWeight K c θ)))

theorem radial_surface_integral (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (F : Point dim → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x,F x ∂radialSurface K c) =
       ∫⁻ θ, ENNReal.ofReal (radialSurfaceWeight K c θ)*F (radialBoundary K c θ) ∂sphereMeasure dim := by
  unfold radialSurface
  rw [lintegral_map hF (radial_boundary_continuous K hc).measurable]
  exact lintegral_withDensity_eq_lintegral_mul _ (ENNReal.measurable_ofReal.comp (radial_surface_weight_measurable K hc))
    (hF.comp (radial_boundary_continuous K hc).measurable)

#print axioms radial_radius_bounds
#print axioms gauge_deriv_lower_ae
#print axioms radial_surface_weight_bounds
#print axioms radial_surface_integral
end RobinFull
