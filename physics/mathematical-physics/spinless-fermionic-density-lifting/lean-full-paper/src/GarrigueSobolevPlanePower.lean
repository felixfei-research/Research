import GarrigueSobolevSlices

noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Measure Set
namespace GarrigueFull
variable {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
variable (μ : Measure E) [IsAddHaarMeasure μ]

theorem sobolev_plane_power_step (hd : Module.finrank ℝ E = 2)
    {u : E → H} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (k : ℝ≥0) (hk : 1 < k) :
    (eLpNorm u (2 * (k:ℝ≥0∞)) μ) ^ (k:ℝ) ≤
      (eLpNormLESNormFDerivOneConst μ 2 : ℝ≥0∞) * (k:ℝ≥0∞) *
      ((∫⁻ x, ‖u x‖ₑ ^ (2*((k:ℝ)-1)) ∂μ) ^ ((2:ℝ)⁻¹)) *
      eLpNorm (fderiv ℝ u) 2 μ := by
  let v : E→ℝ := fun x => ‖u x‖ ^ (k:ℝ)
  have hkR : 1 < (k:ℝ) := by exact_mod_cast hk
  have hv : ContDiff ℝ 1 v := hu.norm_rpow hkR
  have hvc : HasCompactSupport v := hc.norm.rpow_const (by linarith)
  have hp : NNReal.HolderConjugate (Module.finrank ℝ E) 2 := by rw [hd]; exact NNReal.HolderConjugate.two_two
  have hg := eLpNorm_le_eLpNorm_fderiv_one μ hv hvc hp
  change eLpNorm v (2:ℝ≥0∞) μ ≤ (eLpNormLESNormFDerivOneConst μ 2 : ℝ≥0∞) * eLpNorm (fderiv ℝ v) 1 μ at hg
  rw [show eLpNorm v (2:ℝ≥0∞) μ =
      eLpNorm u (2*(k:ℝ≥0∞)) μ ^ (k:ℝ) by
        unfold v
        rw [eLpNorm_norm_rpow _ (by linarith), ENNReal.ofReal_coe_nnreal],
    eLpNorm_one_eq_lintegral_enorm] at hg
  have hder : (∫⁻ x, ‖fderiv ℝ v x‖ₑ ∂μ) ≤
      (k:ℝ≥0∞) * ∫⁻ x, ‖u x‖ₑ ^ ((k:ℝ)-1) * ‖fderiv ℝ u x‖ₑ ∂μ := by
    rw [← lintegral_const_mul'' _ _]
    · apply lintegral_mono
      intro x
      change ‖fderiv ℝ v x‖ₑ ≤ (k:ℝ≥0∞) * (‖u x‖ₑ ^ ((k:ℝ)-1) * ‖fderiv ℝ u x‖ₑ)
      rw [← mul_assoc]
      exact enorm_fderiv_norm_rpow_le (hu.differentiable le_rfl) hk
    · exact ((hu.continuous.enorm.measurable.pow_const _).mul
        ((hu.continuous_fderiv (by norm_num)).enorm.measurable)).aemeasurable
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (hu.continuous.enorm.measurable.aemeasurable.pow_const ((k:ℝ)-1))
      ((hu.continuous_fderiv (by norm_num)).enorm.measurable.aemeasurable)
  have hh' : (∫⁻ x, ‖u x‖ₑ ^ ((k:ℝ)-1) * ‖fderiv ℝ u x‖ₑ ∂μ) ≤
      (∫⁻ x, ‖u x‖ₑ ^ (2*((k:ℝ)-1)) ∂μ) ^ ((2:ℝ)⁻¹) *
      eLpNorm (fderiv ℝ u) 2 μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
    simp only [ENNReal.toReal_ofNat]
    simpa only [Pi.mul_apply, ← ENNReal.rpow_mul, mul_comm ((k:ℝ)-1), one_div] using hh
  calc
    _ ≤ (eLpNormLESNormFDerivOneConst μ 2 : ℝ≥0∞) *
      ∫⁻ x, ‖fderiv ℝ v x‖ₑ ∂μ := hg
    _ ≤ (eLpNormLESNormFDerivOneConst μ 2 : ℝ≥0∞) * ((k:ℝ≥0∞) *
      ∫⁻ x, ‖u x‖ₑ ^ ((k:ℝ)-1) * ‖fderiv ℝ u x‖ₑ ∂μ) :=
        mul_le_mul_left' hder _
    _ ≤ _ := by rw [mul_assoc,mul_assoc]; exact mul_le_mul_left' (mul_le_mul_left' hh' _) _

#print axioms sobolev_plane_power_step
end GarrigueFull
