import GarrigueSmoothPlanePotential

noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Measure Set
namespace GarrigueFull
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem potential_bound_line
    (w : ℝ→ℝ≥0∞) (hw : AEMeasurable w volume)
    (hm : (∫⁻ x, w x) ≠ ⊤) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u:ℝ→H, ContDiff ℝ 1 u → HasCompactSupport u →
      (∫⁻ x, w x*‖u x‖ₑ^(2:ℝ)) ≤
      C*((∫⁻ x,‖u x‖ₑ^(2:ℝ))+(∫⁻ x,‖fderiv ℝ u x‖ₑ^(2:ℝ))) := by
  refine ⟨2*(∫⁻ x,w x),ENNReal.mul_ne_top (by simp) hm,?_⟩
  intro u hu hc
  let U := eLpNorm u 2 volume
  let D := eLpNorm (fderiv ℝ u) 2 volume
  have he : (∫⁻ x,‖u x‖ₑ^(2:ℝ))=U^(2:ℝ) := by
    unfold U
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp),ENNReal.toReal_ofNat,← ENNReal.rpow_mul]
    norm_num
  have hd : (∫⁻ x,‖fderiv ℝ u x‖ₑ^(2:ℝ))=D^(2:ℝ) := by
    unfold D
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp),ENNReal.toReal_ofNat,← ENNReal.rpow_mul]
    norm_num
  have hp : U*D ≤ U^(2:ℝ)+D^(2:ℝ) := by
    rcases le_total U D with h|h
    · exact (mul_le_mul_right' h D).trans (by simp only [ENNReal.rpow_ofNat,pow_two]; exact le_add_self)
    · exact (mul_le_mul_left' h U).trans (by simp only [ENNReal.rpow_ofNat,pow_two]; exact le_self_add)
  rw [he,hd]
  calc
    _ ≤ ∫⁻ x,w x*(2*U*D) := lintegral_mono fun x => mul_le_mul_left' (sobolev_line_smooth_point u hu hc x) _
    _ = (2*(∫⁻ x,w x))*(U*D) := by
      rw [lintegral_mul_const'' _ hw]; ring
    _ ≤ _ := mul_le_mul_left' hp _

variable {E : Type*} [MeasurableSpace E] (μ : Measure E)

theorem potential_bound_bounded (w:E→ℝ≥0∞) {M:ℝ≥0∞}
    (hM : ∀ᵐ x ∂μ,w x ≤ M) (u:E→H) (hu:AEStronglyMeasurable u μ) :
    (∫⁻ x,w x*‖u x‖ₑ^(2:ℝ) ∂μ) ≤ M*(∫⁻ x,‖u x‖ₑ^(2:ℝ) ∂μ) := by
  have h := lintegral_mono_ae (hM.mono fun x hx=>mul_le_mul_right' hx (‖u x‖ₑ^(2:ℝ)))
  refine h.trans ?_
  rw [lintegral_const_mul'' _ (hu.enorm.pow_const (2:ℝ))]

#print axioms potential_bound_line
#print axioms potential_bound_bounded
end GarrigueFull
