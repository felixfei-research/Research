import SteklovSmoothCore

noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology
namespace SharpSteklov
set_option maxHeartbeats 2000000

theorem steklov_memLp_norm_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α→ℝ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal ‖hf.toLp f‖^2 = ∫⁻ z,ENNReal.ofReal ((f z)^2) ∂μ := by
  -- use ofReal of norm squared to retain exact finite expression
  rw [←ENNReal.ofReal_pow (norm_nonneg _) 2,EndoConnected.endo_memLp_norm_sq hf]
  exact ofReal_integral_eq_lintegral_ofReal (memLp_two_iff_integrable_sq hf.aestronglyMeasurable |>.1 hf)
    (ae_of_all _ fun z=>sq_nonneg _)

theorem steklov_smooth_mass_link (K : DiameterAlignedBody) {u : Plane→ℝ} (hu : ContDiff ℝ 1 u) :
    steklovSmoothMass K u=ENNReal.ofReal ‖steklovMassMap K (steklovSmoothJet K u hu)‖^2 := by
  change _=ENNReal.ofReal ‖(steklov_bulk_cont_memLp K hu.continuous).toLp u‖^2
  exact (steklov_memLp_norm_lintegral _).symm

theorem steklov_smooth_trace_link (K : DiameterAlignedBody) {u : Plane→ℝ} (hu : ContDiff ℝ 1 u) :
    steklovSmoothTrace K u=ENNReal.ofReal ‖steklovTraceMap K (steklovSmoothJet K u hu)‖^2 := by
  change _=ENNReal.ofReal ‖(steklov_trace_cont_memLp K hu.continuous).toLp u‖^2
  exact (steklov_memLp_norm_lintegral _).symm

theorem steklov_smooth_energy_link (K : DiameterAlignedBody) {u : Plane→ℝ} (hu : ContDiff ℝ 1 u) :
    steklovSmoothEnergy K u=ENNReal.ofReal ‖steklovDxMap K (steklovSmoothJet K u hu)‖^2+
      ENNReal.ofReal ‖steklovDyMap K (steklovSmoothJet K u hu)‖^2 := by
  change _=ENNReal.ofReal ‖(steklov_bulk_cont_memLp K (steklov_partial_cont hu 0)).toLp (steklovPartial 0 u)‖^2+
      ENNReal.ofReal ‖(steklov_bulk_cont_memLp K (steklov_partial_cont hu 1)).toLp (steklovPartial 1 u)‖^2
  rw [steklov_memLp_norm_lintegral,steklov_memLp_norm_lintegral]
  unfold steklovSmoothEnergy steklovEnergyDensity
  simp_rw [steklovSmoothGradientSq,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  have hm : Measurable (fun z=>ENNReal.ofReal ((steklovPartial 0 u z)^2)) :=
    ENNReal.measurable_ofReal.comp ((steklov_partial_cont hu 0).pow 2).measurable
  exact lintegral_add_left hm (fun z=>ENNReal.ofReal ((steklovPartial 1 u z)^2))

#print axioms steklov_memLp_norm_lintegral
#print axioms steklov_smooth_mass_link
#print axioms steklov_smooth_trace_link
#print axioms steklov_smooth_energy_link
end SharpSteklov
