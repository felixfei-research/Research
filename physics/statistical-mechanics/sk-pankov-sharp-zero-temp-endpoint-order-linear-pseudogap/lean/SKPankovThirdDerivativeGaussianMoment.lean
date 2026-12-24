import SKPankovCenterDensityScale

/-!
The whole-line weighted third-derivative moment estimate in §4, displayed
immediately after the cubic and quartic orders. The analytic input is the
actual Gaussian tail of D=∂³_x m. The integral proof uses the real central
density upper bound and ratio floor machinery already separated in §3,
with an explicit square-completion constant and the exact Gaussian integral.
-/

noncomputable section
open Set MeasureTheory

namespace SKPankovContact

def thirdDerivativeMomentConstant (a P beta LD : ℝ) : ℝ :=
  P * LD ^ 2 * Real.exp (a ^ 2 / (4 * beta)) * Real.sqrt (Real.pi / beta)

private theorem complete_square_for_double_gaussian (a y : ℝ) {beta : ℝ} (hb : 0 < beta) :
    -(2 * beta) * y ^ 2 + a * |y| ≤ a ^ 2 / (4 * beta) - beta * y ^ 2 := by
  apply sub_nonneg.mp
  have heq :
      a ^ 2 / (4 * beta) - beta * y ^ 2 - (-(2 * beta) * y ^ 2 + a * |y|) =
      (2 * beta * |y| - a) ^ 2 / (4 * beta) := by
    rw [sub_sq, mul_pow, mul_pow, sq_abs]
    field_simp [hb.ne'] <;> ring
  rw [heq]
  exact div_nonneg (sq_nonneg _) (by positivity)

/-- The Gaussian derivative envelope and global density envelope imply the
literal whole-line weighted moment rate s⁻⁴; Gaussian scaling is proved. -/
theorem third_derivative_moment_from_gaussian_and_density
    (s a P beta LD : ℝ) (p D : ℝ → ℝ)
    (hs : 0 < s) (hP : 0 < P) (hb : 0 < beta) (hLD : 0 < LD)
    (hp : ∀ x, 0 ≤ p x)
    (hDensity : ∀ x, p x ≤ P * s * Real.exp (a * |x / s|))
    (hGauss : ∀ x, |D x| ≤ LD / s ^ 3 * Real.exp (-beta * (x / s) ^ 2))
    (hI : Integrable (fun x => p x * D x ^ 2)) :
    (∫ x : ℝ, p x * D x ^ 2) ≤ thirdDerivativeMomentConstant a P beta LD / s ^ 4 := by
  let w : ℝ := beta / s ^ 2
  let F : ℝ := (P * s) * (LD / s ^ 3) ^ 2 * Real.exp (a ^ 2 / (4 * beta))
  have hw : 0 < w := by dsimp only [w]; positivity
  have hDom : Integrable (fun x : ℝ => F * Real.exp (-w * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hw).const_mul F
  have hPoint (x : ℝ) : p x * D x ^ 2 ≤ F * Real.exp (-w * x ^ 2) := by
    let y : ℝ := x / s
    have hR : Real.exp (-beta * y ^ 2) ^ (2 : ℕ) =
        Real.exp (-(2 * beta) * y ^ 2) := by
      rw [pow_two, ← Real.exp_add]
      congr 1 <;> ring
    have hDs : D x ^ 2 ≤ (LD / s ^ 3) ^ 2 * Real.exp (-(2 * beta) * y ^ 2) := by
      have h := pow_le_pow_left₀ (abs_nonneg (D x)) (hGauss x) (2 : ℕ)
      change |D x| ^ (2 : ℕ) ≤ (LD / s ^ 3 * Real.exp (-beta * y ^ 2)) ^ (2 : ℕ) at h
      simpa only [sq_abs, mul_pow, hR] using h
    have hExp : Real.exp (a * |y|) * Real.exp (-(2 * beta) * y ^ 2) ≤
        Real.exp (a ^ 2 / (4 * beta)) * Real.exp (-w * x ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have hScale : beta * y ^ 2 = w * x ^ 2 := by
        dsimp only [y, w]
        field_simp [hs.ne'] <;> ring
      have h := complete_square_for_double_gaussian a y hb
      rw [hScale] at h
      linarith [h]
    calc
      _ ≤ (P * s * Real.exp (a * |y|)) *
          ((LD / s ^ 3) ^ 2 * Real.exp (-(2 * beta) * y ^ 2)) :=
        mul_le_mul (hDensity x) hDs (sq_nonneg _) (by positivity)
      _ = ((P * s) * (LD / s ^ 3) ^ 2) *
          (Real.exp (a * |y|) * Real.exp (-(2 * beta) * y ^ 2)) := by ring
      _ ≤ ((P * s) * (LD / s ^ 3) ^ 2) *
          (Real.exp (a ^ 2 / (4 * beta)) * Real.exp (-w * x ^ 2)) :=
        mul_le_mul_of_nonneg_left hExp (by positivity)
      _ = _ := by dsimp only [F]; ring
  have hRoot : Real.sqrt (Real.pi / w) = s * Real.sqrt (Real.pi / beta) := by
    have hArg : Real.pi / w = s ^ 2 * (Real.pi / beta) := by
      dsimp only [w]
      field_simp [hb.ne', hs.ne'] <;> ring
    rw [hArg, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs, abs_of_pos hs]
  calc
    _ ≤ ∫ x : ℝ, F * Real.exp (-w * x ^ 2) := integral_mono hI hDom hPoint
    _ = _ := by
      rw [integral_const_mul, integral_gaussian, hRoot]
      dsimp only [F, thirdDerivativeMomentConstant]
      field_simp [hs.ne'] <;> ring

/-- Insert the actual full density ratio and the center upper estimate, so the
global density envelope needed in the moment bound is not an extra premise. -/
theorem third_derivative_moment_from_original_ratio
    (s G a c beta LD : ℝ) (p D : ℝ → ℝ)
    (hs : 0 < s) (hc : 0 < c) (hb : 0 < beta) (hLD : 0 < LD)
    (hp : ∀ x, 0 ≤ p x) (hCenter : c * p 0 ≤ s) (hGscale : G * s ≤ a)
    (hRatio : ∀ x, p x ≤ p 0 * Real.exp (G * |x|))
    (hGauss : ∀ x, |D x| ≤ LD / s ^ 3 * Real.exp (-beta * (x / s) ^ 2))
    (hI : Integrable (fun x => p x * D x ^ 2)) :
    (∫ x : ℝ, p x * D x ^ 2) ≤ thirdDerivativeMomentConstant a c⁻¹ beta LD / s ^ 4 := by
  have hCenter' : p 0 ≤ s / c :=
    (le_div_iff₀ hc).2 (by simpa only [mul_comm] using hCenter)
  have hG' : G ≤ a / s := (le_div_iff₀ hs).2 hGscale
  have hDensity (x : ℝ) : p x ≤ c⁻¹ * s * Real.exp (a * |x / s|) := by
    have hLin : G * |x| ≤ a * |x / s| := by
      calc
        _ ≤ (a / s) * |x| := mul_le_mul_of_nonneg_right hG' (abs_nonneg x)
        _ = _ := by rw [abs_div, abs_of_pos hs]; ring
    calc
      _ ≤ p 0 * Real.exp (G * |x|) := hRatio x
      _ ≤ (s / c) * Real.exp (a * |x / s|) :=
        mul_le_mul hCenter' (Real.exp_le_exp.2 hLin) (Real.exp_pos _).le
          (div_nonneg hs.le hc.le)
      _ = _ := by ring
  exact third_derivative_moment_from_gaussian_and_density s a c⁻¹ beta LD p D hs
    (inv_pos.mpr hc) hb hLD hp hDensity hGauss hI

end SKPankovContact

#print axioms SKPankovContact.third_derivative_moment_from_original_ratio
