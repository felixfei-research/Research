import RobinRadialTraceIntegrated
import RobinGraphDilationGap

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 2000000

theorem smooth_trace_interpolation (K : CenteredRegion dim) :
    ∃ A B : ℝ, 0≤A ∧ 0≤B ∧
      ∀ (u : Point dim→ℝ) (hu : ContDiff ℝ 1 u) (δ : ℝ), 0<δ → δ≤1/2 →
        ‖(surface_cont_memLp K hu.continuous).toLp u‖^2 ≤
        (A/δ)*‖massMap K.region.carrier (regionJet K.region u hu)‖^2 +
        (B*δ)*(∑ i : Fin dim, ‖partialMap K.region.carrier i (regionJet K.region u hu)‖^2) := by
  obtain ⟨m,M,hm,hR⟩ := radial_radius_bounds K.region K.inside
  obtain ⟨C,hC,hW⟩ := radial_surface_weight_bounds K.region K.inside
  let a := m*(m/2)^(dim-1)
  have ha : 0<a := by dsimp [a]; positivity
  refine ⟨2*C/a,M^2*C/a,by positivity,by positivity,?_⟩
  intro u hu δ hδ hδ2
  have H := radial_trace_lintegral_bound K hu hm hR hC (fun θ => (hW θ).2) hδ hδ2
  rw [←SharpSteklov.steklov_memLp_norm_lintegral (surface_cont_memLp K hu.continuous),
    ←SharpSteklov.steklov_memLp_norm_lintegral
      (cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hu.continuous),
    smooth_energy_norm K.region hu] at H
  have hRhs : ENNReal.ofReal (2*C) * ENNReal.ofReal
      ‖(cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hu.continuous).toLp u‖^2 +
      ENNReal.ofReal (δ^2*M^2*C) * ENNReal.ofReal
      (∑ i : Fin dim,‖partialMap K.region.carrier i (regionJet K.region u hu)‖^2) ≠ ⊤ := by finiteness
  have H' := ENNReal.toReal_mono hRhs H
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤δ*m*(m/2)^(dim-1)),
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤2*C),
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (norm_nonneg _),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity : 0≤δ^2*M^2*C),
    ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _=>sq_nonneg _))] at H'
  rw [regionJet_mass]
  have hδa : 0<δ*a := mul_pos hδ ha
  apply (mul_le_mul_iff_right₀ hδa).mp
  calc
    _ ≤ 2*C*‖(cont_memLp_bounded_region K.region.compactClosure subset_closure K.region.open_carrier.measurableSet hu.continuous).toLp u‖^2 +
       δ^2*M^2*C*(∑ i : Fin dim, ‖partialMap K.region.carrier i (regionJet K.region u hu)‖^2) := by
         simpa only [a,mul_assoc,mul_comm,mul_left_comm] using H'
    _ = _ := by
      field_simp [ha.ne',hδ.ne']

#print axioms smooth_trace_interpolation
end RobinFull
