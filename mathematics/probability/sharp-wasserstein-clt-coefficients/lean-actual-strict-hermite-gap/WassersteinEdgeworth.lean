import WassersteinActualLaw
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal NNReal
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1000000

def hermiteA : ℝ := (6 * Real.sqrt 2)⁻¹
def scale (n : ℕ) : ℝ := (Real.sqrt (n:ℝ))⁻¹
def freqStep (n : ℕ) (u : ℝ) : ℂ :=
  ((scale n*u/Real.sqrt 2 : ℝ):ℂ) * Complex.I

theorem normalized_closed_char (n : ℕ) (hn : 0<n) (u : ℝ) :
    charFun (normalizedSumLaw n) u =
      Complex.exp (-((u:ℂ)^2)/4) *
        ((Complex.exp (-freqStep n u)) * (1-freqStep n u)⁻¹)^n := by
  rw [normalizedSum_char_power,trueScalar_char]
  change (Complex.exp (-((scale n*u : ℝ):ℂ)^2/4) *
    (Complex.exp (-((scale n*u/Real.sqrt 2 : ℝ):ℂ)*Complex.I)*
      (1-freqStep n u)⁻¹))^n = _
  have hz : -((scale n*u/Real.sqrt 2 : ℝ):ℂ)*Complex.I = -freqStep n u := by
    rw [freqStep,neg_mul]
  rw [hz,mul_pow,← Complex.exp_nat_mul]
  congr 1
  congr 1
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hnC : ((n:ℕ):ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hsR : (Real.sqrt (n:ℝ))^2 = n := Real.sq_sqrt hnR.le
  have hsC : ((Real.sqrt (n:ℝ):ℝ):ℂ)^2 = n := by exact_mod_cast hsR
  have hS : (Real.sqrt (n:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hnR).ne'
  unfold scale
  push_cast
  rw [mul_pow, inv_pow, hsC]
  field_simp

theorem oneMinusInvLog_remainder {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖Complex.log (1-z)⁻¹ - (z + z^2/2 + z^3/3)‖ ≤ ‖z‖^4 / 2 := by
  have H := Complex.norm_log_one_sub_inv_add_logTaylor_neg_le 3
    (lt_of_le_of_lt hz (by norm_num))
  have E : Complex.logTaylor 4 (-z) = -(z + z^2/2 + z^3/3) := by
    simp [Complex.logTaylor_succ,Complex.logTaylor_zero]
    ring
  rw [E,← sub_eq_add_neg] at H
  refine H.trans ?_
  have hi : (1-‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hi (pow_nonneg (norm_nonneg z) 4)]

end HermiteGap
