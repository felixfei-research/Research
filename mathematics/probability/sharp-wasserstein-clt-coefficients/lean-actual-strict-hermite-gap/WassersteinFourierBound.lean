import WassersteinEdgeworthEnvelope

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal NNReal
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1800000

theorem hermiteA_nn : 0 ≤ hermiteA := by unfold hermiteA; positivity
theorem scale_nn (n : ℕ) : 0 ≤ scale n := by unfold scale; positivity
theorem scale_pos (n : ℕ) (hn : 0<n) : 0 < scale n := by unfold scale; positivity
theorem scale_le_one (n : ℕ) (hn : 0<n) : scale n ≤ 1 := by
  unfold scale
  refine inv_le_one_of_one_le₀ ?_
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  simpa using Real.sqrt_le_sqrt h

theorem hermiteA_le_one : hermiteA ≤ 1 := by
  unfold hermiteA
  have h : (1:ℝ) ≤ Real.sqrt 2 := by simpa using Real.sqrt_le_sqrt (show (1:ℝ)≤2 by norm_num)
  apply inv_le_one_of_one_le₀
  linarith

theorem leading_norm (n : ℕ) (u : ℝ) :
    ‖edgeLeading n u‖ ≤ scale n * |u|^3 := by
  unfold edgeLeading
  rw [norm_mul,norm_pow,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (scale_nn n) hermiteA_nn)]
  exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hermiteA_le_one (scale_nn n)])
    (pow_nonneg (abs_nonneg _) _)

def gaussChar (u : ℝ) : ℂ := Complex.exp (-((u:ℂ)^2)/2)

theorem gaussChar_norm (u : ℝ) : ‖gaussChar u‖ = Real.exp (-u^2/2) := by
  rw [gaussChar,Complex.norm_exp,←Complex.ofReal_pow,←Complex.ofReal_neg,←Complex.ofReal_ofNat,
    ←Complex.ofReal_div]
  rfl

theorem local_edge_fourier_error (n : ℕ) (hn : 0<n) (u : ℝ)
    (hz : ‖freqStep n u‖ ≤ 1/2)
    (hsmall : ‖edgeLeading n u + edgeRemainder n u‖ ≤ 1) :
    ‖charFun (normalizedSumLaw n) u - gaussChar u * (1+edgeLeading n u)‖ ≤
      Real.exp (-u^2/2) * ((scale n * |u|^3+(scale n)^2*|u|^4/8)^2+
        (scale n)^2*|u|^4/8) := by
  rw [normalized_true_local_log n hn u hz,← gaussChar,← mul_sub,norm_mul,gaussChar_norm]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  let L := edgeLeading n u
  let R := edgeRemainder n u
  have hre : ‖R‖ ≤ scale n ^ 2 * |u| ^ 4 / 8 := scaled_log_remainder_bound n hn u hz
  have hle : ‖L+R‖ ≤ scale n * |u|^3+(scale n)^2*|u|^4/8 :=
    (norm_add_le _ _).trans (add_le_add (leading_norm n u) hre)
  have hs := Complex.norm_exp_sub_one_sub_id_le hsmall
  have e : Complex.exp (L+R) - (1+L) = (Complex.exp (L+R)-1-(L+R))+R := by ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add ((hs).trans (pow_le_pow_left₀ (norm_nonneg _) hle _)) hre)

end HermiteGap
