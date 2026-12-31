import GarrigueSobolevPlaneAll

noncomputable section
open scoped ENNReal NNReal
open MeasureTheory Set
namespace GarrigueFull
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem sobolev_line_smooth_point (u : ℝ→H) (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (x : ℝ) :
    ‖u x‖ₑ ^ (2:ℝ) ≤ 2*eLpNorm u 2 volume * eLpNorm (fderiv ℝ u) 2 volume := by
  let v : ℝ→ℝ := fun y => ‖u y‖ ^ (2:ℝ)
  have hv : ContDiff ℝ 1 v := hu.norm_rpow (by norm_num)
  have hvc : HasCompactSupport v := hc.norm.rpow_const (by norm_num)
  have hval : ‖v x‖ₑ = ‖u x‖ₑ ^ (2:ℝ) := by
    rw [show v x = ‖u x‖ ^ (2:ℝ) by rfl, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg (by positivity)]
    change ENNReal.ofReal (‖u x‖ ^ (2:ℝ)) = _
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), ofReal_norm_eq_enorm]
  have h : ‖u x‖ₑ ^ (2:ℝ) ≤ ∫⁻ y, ‖fderiv ℝ v y‖ₑ := by
    rw [← hval]
    calc
      _ ≤ ∫⁻ y in Iic x, ‖deriv v y‖ₑ := hvc.enorm_le_lintegral_Ici_deriv hv x
      _ ≤ ∫⁻ y, ‖deriv v y‖ₑ := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by congr 1; funext y; rw [← ofReal_norm_eq_enorm, norm_deriv_eq_norm_fderiv, ofReal_norm_eq_enorm]
  have hd : (∫⁻ y, ‖fderiv ℝ v y‖ₑ) ≤ 2 * ∫⁻ y, ‖u y‖ₑ * ‖fderiv ℝ u y‖ₑ := by
    rw [← lintegral_const_mul'' _ _]
    · apply lintegral_mono
      intro y
      change ‖fderiv ℝ v y‖ₑ ≤ 2*(‖u y‖ₑ * ‖fderiv ℝ u y‖ₑ)
      have hy := enorm_fderiv_norm_rpow_le (hu.differentiable le_rfl) (x:=y) (p:=(2:ℝ≥0)) (by norm_num)
      norm_num at hy
      simpa [v, mul_assoc] using hy
    · exact (hu.continuous.enorm.measurable.mul ((hu.continuous_fderiv (by norm_num)).enorm.measurable)).aemeasurable
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
    hu.continuous.enorm.measurable.aemeasurable
    ((hu.continuous_fderiv (by norm_num)).enorm.measurable.aemeasurable)
  have hh' : (∫⁻ y, ‖u y‖ₑ * ‖fderiv ℝ u y‖ₑ) ≤ eLpNorm u 2 volume * eLpNorm (fderiv ℝ u) 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp),eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
    simpa only [Pi.mul_apply,ENNReal.toReal_ofNat] using hh
  exact h.trans (hd.trans (by rw [mul_assoc]; exact mul_le_mul_left' hh' _))

#print axioms sobolev_line_smooth_point
end GarrigueFull
