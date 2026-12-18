import CapStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

noncomputable section
namespace SphericalCap
open Real

def gammaLogCorrection (b x : ℝ) : ℝ :=
  log (Gamma (x-b)) - log (Gamma x) + b * log x

theorem gammaLogCorrection_step (b x : ℝ) (hx : 0 < x) (hb : b < x) :
    gammaLogCorrection b (x+1) - gammaLogCorrection b x =
      log (1-b/x) + b*log (1+1/x) := by
  have hxb : 0 < x-b := sub_pos.mpr hb
  have hx1 : 0 < x+1 := by linarith
  have h1 : x+1-b = x-b+1 := by ring
  have h2 : 1-b/x = (x-b)/x := by field_simp
  have h3 : 1+1/x = (x+1)/x := by field_simp
  unfold gammaLogCorrection
  rw [h1, Gamma_add_one hxb.ne', Gamma_add_one hx.ne', h2, h3,
    log_mul hxb.ne' (Gamma_pos_of_pos hxb).ne',
    log_mul hx.ne' (Gamma_pos_of_pos hx).ne',
    log_div hxb.ne' hx.ne', log_div hx1.ne' hx.ne']
  ring

theorem gammaLogCorrection_step_error (b t : ℝ) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1/2) :
    |log (1-b*t) + b*log (1+t) + b*(b+1)/2*t^2| ≤ 4*t^3 := by
  have hbt : 0 ≤ b*t := mul_nonneg hb ht
  have hbtt : b*t ≤ t := mul_le_of_le_one_left ht hb1
  have hh (u : ℝ) (hu : |u| ≤ t) :
      |u + u^2/2 + log (1-u)| ≤ 2*t^3 := by
    have hz : |u| < 1 := by linarith
    have h := Real.abs_log_sub_add_sum_range_le hz 2
    simp [Finset.sum_range_succ] at h
    norm_num at h
    have hden : 0 < 1-|u| := by linarith
    have hp : |u|^3 ≤ t^3 := pow_le_pow_left₀ (abs_nonneg _) hu _
    have hq : 0 ≤ t^3 := pow_nonneg ht _
    apply (show |u + u^2/2 + log (1-u)| ≤ |u|^3/(1-|u|) by simpa using h).trans
    rw [div_le_iff₀ hden]
    have hz' : 0 ≤ 1-2*|u| := by linarith
    nlinarith only [hp, mul_nonneg hq hz']
  have hA := hh (b*t) (by rwa [abs_of_nonneg hbt])
  have hB := hh (-t) (by simpa [abs_of_nonneg ht])
  let A := b*t + (b*t)^2/2 + log (1-b*t)
  let B := -t + (-t)^2/2 + log (1-(-t))
  have hAB : log (1-b*t) + b*log (1+t) + b*(b+1)/2*t^2 = A+b*B := by
    dsimp [A,B]
    rw [sub_neg_eq_add]
    ring
  rw [hAB]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hb]
  have hC : b * |B| ≤ 2*t^3 :=
    (mul_le_of_le_one_left (abs_nonneg _) hb1).trans hB
  linarith

#print axioms gammaLogCorrection_step
#print axioms gammaLogCorrection_step_error
end SphericalCap
