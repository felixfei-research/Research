import GarrigueSmoothPotentialBounds

noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Measure Set
namespace GarrigueFull
variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
variable (μ : Measure E) [IsAddHaarMeasure μ]

theorem potential_bound_plane (hd : Module.finrank ℝ E=2)
    (p : ℝ) (hp : 1<p) (w : E→ℝ≥0∞) (hw : AEMeasurable w μ)
    (hm : (∫⁻ x, w x^p ∂μ) ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u:E→H, ContDiff ℝ 1 u → HasCompactSupport u →
      (∫⁻ x, w x*‖u x‖ₑ^(2:ℝ) ∂μ) ≤
      C*((∫⁻ x,‖u x‖ₑ^(2:ℝ) ∂μ)+(∫⁻ x,‖fderiv ℝ u x‖ₑ^(2:ℝ) ∂μ)) := by
  let q := Real.conjExponent p
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq : 1<q := hpq.symm.lt
  obtain ⟨B,hB,hS⟩ := sobolev_plane_all_powers (H:=H) μ hd (2*q) (by linarith)
  let M := (∫⁻ x, w x^p ∂μ)^(1/p)
  refine ⟨M*B^(1/q),?_,?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hm)
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hB)
  intro u hu hc
  let R := max (eLpNorm u 2 μ) (eLpNorm (fderiv ℝ u) 2 μ)
  have hh := smooth_slice_lintegral_holder_square μ hpq hw hu.continuous.aestronglyMeasurable
  have he := ENNReal.rpow_le_rpow (hS u hu hc) (by positivity : 0≤1/q)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,
    show 2*q*(1/q)=2 by field_simp] at he
  have hR : R^(2:ℝ) ≤
      (∫⁻ x,‖u x‖ₑ^(2:ℝ) ∂μ)+(∫⁻ x,‖fderiv ℝ u x‖ₑ^(2:ℝ) ∂μ) := by
    unfold R
    rw [square_integral_eq_norm μ u]
    -- compare the larger of the actual two L2 norms
    have hD : (∫⁻ x,‖fderiv ℝ u x‖ₑ^(2:ℝ) ∂μ)=(eLpNorm (fderiv ℝ u) 2 μ)^(2:ℝ) := by
      rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp),ENNReal.toReal_ofNat,← ENNReal.rpow_mul]
      norm_num
    rw [hD]
    rcases le_total (eLpNorm u 2 μ) (eLpNorm (fderiv ℝ u) 2 μ) with h|h
    · rw [max_eq_right h]; exact le_add_self
    · rw [max_eq_left h]; exact le_self_add
  refine hh.trans ?_
  calc
    _ ≤ M*(B^(1/q)*R^(2:ℝ)) := mul_le_mul_left' he _
    _ = M*B^(1/q)*R^(2:ℝ) := by ring
    _ ≤ _ := mul_le_mul_left' hR _

#print axioms potential_bound_plane
end GarrigueFull
