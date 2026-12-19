import MakTailChoice
open Filter MeasureTheory
open scoped ENNReal
namespace MakWindow
variable {Ω : Type*} [MeasurableSpace Ω]

theorem high_degree_nonnegative_mean (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : Ω→ℕ) (hd : Measurable d) (D : ℕ) (hD : 0<D)
    (A : ℝ) (hA : (∫ ω, (d ω:ℝ)^2 ∂μ) ≤ A)
    (hi : Integrable (fun ω => (d ω:ℝ)^2) μ) :
    (∫⁻ ω,if D<d ω then (d ω:ℝ≥0∞) else 0 ∂μ) ≤ ENNReal.ofReal (A/D) := by
  let f : Ω→ℝ := fun ω => if D<d ω then (d ω:ℝ) else 0
  have hp (ω) : 0≤f ω := by unfold f; split_ifs <;> positivity
  have hm : Measurable f := by
    have hm' := (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp hd
    exact Measurable.ite (measurableSet_lt measurable_const hd) hm' measurable_const
  have hf : Integrable f μ := by
    have h₀ : (0:ℝ)<D := Nat.cast_pos.mpr hD
    apply (hi.div_const (D:ℝ)).mono' hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro ω
    rw [Real.norm_eq_abs,abs_of_nonneg (hp ω)]
    simpa [f] using degree_weight_tail (d ω:ℝ) (D:ℝ) (by positivity) h₀
  have hL (ω) : ENNReal.ofReal (f ω) = if D<d ω then (d ω:ℝ≥0∞) else 0 := by
    unfold f
    split_ifs <;> simp
  simp_rw [←hL]
  rw [←ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hp)]
  exact ENNReal.ofReal_le_ofReal (by
    simpa [f] using expected_high_degree_tail μ d hd (Nat.cast_pos.mpr hD) A hi hA)

end MakWindow
