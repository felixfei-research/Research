import WassersteinEdgeworthLocal

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal NNReal
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 950000

theorem freqStep_re (n : ℕ) (u : ℝ) : (freqStep n u).re = 0 := by
  simp [freqStep,Complex.mul_re]
theorem freqStep_norm (n : ℕ) (u : ℝ) :
    ‖freqStep n u‖ = scale n * |u| / Real.sqrt 2 := by
  rw [freqStep,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_mul,abs_of_nonneg (show 0 ≤ scale n by unfold scale; positivity),
    abs_of_nonneg (Real.sqrt_nonneg _)]

theorem true_normalized_gaussian_envelope (n : ℕ) (hn : 0<n) (u : ℝ) :
    ‖charFun (normalizedSumLaw n) u‖ ≤ Real.exp (-u^2/4) := by
  rw [normalized_closed_char n hn u,norm_mul,norm_pow,norm_mul,Complex.norm_exp,Complex.norm_exp,norm_inv]
  have h₁ : (-(freqStep n u)).re = 0 := by rw [Complex.neg_re,freqStep_re,neg_zero]
  have h₂ : ‖1-freqStep n u‖ ≥ 1 := by
    have h := Complex.abs_re_le_norm (1-freqStep n u)
    simpa [Complex.sub_re,freqStep_re] using h
  have hq : ‖1-freqStep n u‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₂
  have E : (-((u:ℂ)^2)/4).re = -u^2/4 := by
    rw [← Complex.ofReal_pow,←Complex.ofReal_neg,←Complex.ofReal_ofNat,←Complex.ofReal_div]
    rfl
  rw [h₁,Real.exp_zero,one_mul,E]
  exact mul_le_of_le_one_right (Real.exp_nonneg _) (pow_le_one₀ (inv_nonneg.mpr (norm_nonneg _)) hq)

theorem scaled_log_remainder_bound (n : ℕ) (hn : 0<n) (u : ℝ)
    (hu : ‖freqStep n u‖ ≤ 1/2) :
    ‖edgeRemainder n u‖ ≤ (scale n)^2 * |u|^4 / 8 := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn2 : (Real.sqrt (n:ℝ))^2 = n := Real.sq_sqrt hnR.le
  have hsqrt : (Real.sqrt 2)^4 = 4 := by rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (by norm_num)]; norm_num
  calc
    _ ≤ (n:ℝ)*‖freqStep n u‖^4/2 := normalized_log_remainder_bound n u hu
    _ = _ := by
      rw [freqStep_norm,div_pow,mul_pow,hsqrt]
      unfold scale
      rw [inv_pow,inv_pow,show (4:ℕ)=2*2 by decide,pow_mul,hn2]
      field_simp
      <;> ring

end HermiteGap
