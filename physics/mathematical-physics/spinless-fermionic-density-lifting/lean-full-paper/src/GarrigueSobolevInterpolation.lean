import GarrigueSobolevPlaneIteration

noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Measure Set
namespace GarrigueFull
variable {E H : Type*}
  [MeasurableSpace E] [NormedAddCommGroup H]
variable (μ : Measure E)

theorem lintegral_power_interpolate {u : E → H} (hu : AEStronglyMeasurable u μ)
    {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 < t) (ht1 : t < 1) :
    (∫⁻ x, ‖u x‖ₑ ^ (t*a+(1-t)*b) ∂μ) ≤
      (∫⁻ x, ‖u x‖ₑ ^ a ∂μ) ^ t *
      (∫⁻ x, ‖u x‖ₑ ^ b ∂μ) ^ (1-t) := by
  have h1 : 0 < 1-t := by linarith
  have hp : (t⁻¹).HolderConjugate ((1-t)⁻¹) := by
    refine ⟨?_, inv_pos.mpr ht, inv_pos.mpr h1⟩
    simp
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp
    (hu.enorm.pow_const (t*a)) (hu.enorm.pow_const ((1-t)*b))
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul, one_div, inv_inv] at h
  rw [show (t*a)*t⁻¹=a by field_simp,
      show ((1-t)*b)*(1-t)⁻¹=b by field_simp] at h
  simpa only [ENNReal.rpow_add_of_nonneg (t*a) ((1-t)*b)
    (mul_nonneg ht.le ha) (mul_nonneg h1.le hb)] using h

#print axioms lintegral_power_interpolate
end GarrigueFull
