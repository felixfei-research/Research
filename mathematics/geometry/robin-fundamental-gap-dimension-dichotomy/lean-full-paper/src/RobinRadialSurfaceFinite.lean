import RobinRadialSurfaceDensity

noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]

structure CenteredRegion (n : ℕ) where
  region : Region n
  center : Point n
  inside : center∈region.carrier

abbrev surfaceMeasure (K : CenteredRegion dim) := radialSurface K.region K.center

theorem radial_surface_finite (K : Region dim) {c : Point dim} (hc : c∈K.carrier) :
    IsFiniteMeasure (radialSurface K c) := by
  obtain ⟨C,hC,hBound⟩ := radial_surface_weight_bounds K hc
  refine ⟨?_⟩
  have H := radial_surface_integral K hc (fun _=>1) measurable_const
  rw [lintegral_const,one_mul] at H
  simp only [Pi.one_apply,mul_one] at H
  rw [H]
  apply lt_of_le_of_lt (lintegral_mono (fun θ=>ENNReal.ofReal_le_ofReal (hBound θ).2))
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

instance (K : CenteredRegion dim) : IsFiniteMeasure (surfaceMeasure K) :=
  radial_surface_finite K.region K.inside

theorem radial_surface_supported (K : CenteredRegion dim) :
    ∀ᵐ x ∂surfaceMeasure K, x∈frontier K.region.carrier := by
  unfold surfaceMeasure radialSurface
  apply (ae_map_iff (radial_boundary_continuous K.region K.inside).measurable.aemeasurable
    isClosed_frontier.measurableSet).2
  exact ae_of_all _ (radial_boundary_mem K.region K.inside)

theorem surface_cont_memLp (K : CenteredRegion dim) {u : Point dim → ℝ} (hu : Continuous u) :
    MemLp u 2 (surfaceMeasure K) := by
  obtain ⟨M,hM⟩ := (K.region.compactClosure.image hu).isBounded.exists_norm_le
  apply MemLp.of_bound hu.aestronglyMeasurable M
  filter_upwards [radial_surface_supported K] with x hx
  exact hM _ (mem_image_of_mem u (frontier_subset_closure hx))

#print axioms radial_surface_finite
#print axioms radial_surface_supported
#print axioms surface_cont_memLp
end RobinFull
