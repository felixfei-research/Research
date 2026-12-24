import SKPankovContactGammaUpper
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Real.Sqrt

/-!
Original §3 central density estimate (core), before the terminal inverse
flow. At s=√(1-t), the contact integral and derivative bound give the upper
bound on p(0); the contact integral and Gaussian magnetization barrier give
the lower bound. The Gaussian integral is evaluated at the real scale s.
The two density-ratio inputs are those proved using the Chen bridge; the
Gaussian barrier and derivative bound are explicit analytic inputs.
-/

noncomputable section
open Set MeasureTheory
open scoped Interval

namespace SKPankovContact

def ratioCoreFloor (a K : ℝ) : ℝ := Real.exp (-(K ^ 2) - a * K)

def gaussianTailCoefficient (a D beta : ℝ) : ℝ :=
  D * Real.exp (a ^ 2 / (2 * beta)) * Real.sqrt (Real.pi / (beta / 2))

theorem gaussianTailCoefficient_pos (a : ℝ) {D beta : ℝ} (hD : 0 < D) (hb : 0 < beta) :
    0 < gaussianTailCoefficient a D beta := by
  unfold gaussianTailCoefficient
  exact mul_pos (mul_pos hD (Real.exp_pos _))
    (Real.sqrt_pos.2 (div_pos Real.pi_pos (by positivity)))

/-- Exact lower ratio on a fixed multiple of the true s-scale. -/
theorem density_ratio_floor_on_scaled_core (t s G a K : ℝ) (p : ℝ → ℝ)
    (ht : (1 : ℝ) / 2 ≤ t) (hs : 0 < s) (hsOne : s ≤ 1)
    (hG : 0 ≤ G) (hGscale : G * s ≤ a) (hK : 0 ≤ K) (hp₀ : 0 ≤ p 0)
    (hRatio : ∀ x, Real.exp (-x ^ 2 / (2 * t) - G * |x|) * p 0 ≤ p x)
    (x : ℝ) (hx : |x| ≤ K * s) : ratioCoreFloor a K * p 0 ≤ p x := by
  have hxK : |x| ≤ K := hx.trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsOne hK)
  have hSq : x ^ 2 ≤ K ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hxK (2 : ℕ)
  have hQuad : x ^ 2 / (2 * t) ≤ K ^ 2 := by
    apply (div_le_iff₀ (show 0 < 2 * t by linarith)).2
    exact hSq.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 ≤ 2 * t by linarith)
        (sq_nonneg K))
  have hLin : G * |x| ≤ a * K := by
    calc
      _ ≤ G * (K * s) := mul_le_mul_of_nonneg_left hx hG
      _ = K * (G * s) := by ring
      _ ≤ K * a := mul_le_mul_of_nonneg_left hGscale hK
      _ = _ := mul_comm _ _
  have hExp : -(K ^ 2) - a * K ≤ -x ^ 2 / (2 * t) - G * |x| := by
    have hneg : -x ^ 2 / (2 * t) = -(x ^ 2 / (2 * t)) := by ring
    rw [hneg]
    linarith
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hExp) hp₀).trans (hRatio x)

private theorem gaussian_linear_exponent_bound (a y : ℝ) {beta : ℝ} (hb : 0 < beta) :
    -beta * y ^ 2 + a * |y| ≤ a ^ 2 / (2 * beta) - (beta / 2) * y ^ 2 := by
  have hSq : 0 ≤ beta ^ 2 * y ^ 2 - 2 * beta * a * |y| + a ^ 2 := by
    calc
      0 ≤ (beta * |y| - a) ^ 2 := sq_nonneg _
      _ = _ := by rw [sub_sq, mul_pow, sq_abs]; ring
  apply sub_nonneg.mp
  have heq :
      a ^ 2 / (2 * beta) - (beta / 2) * y ^ 2 - (-beta * y ^ 2 + a * |y|) =
        (beta ^ 2 * y ^ 2 - 2 * beta * a * |y| + a ^ 2) / (2 * beta) := by
    field_simp [hb.ne'] <;> ring
  rw [heq]
  exact div_nonneg hSq (by positivity)

/-- Exact lower central-density order, obtained from the whole contact
integral and a Gaussian, not from an assumed p(0) lower bound. -/
theorem center_lower_from_gaussian_contact
    (s G a D beta : ℝ) (p m : ℝ → ℝ)
    (hs : 0 < s) (hGscale : G * s ≤ a) (hD : 0 < D) (hb : 0 < beta)
    (hp : ∀ x, 0 ≤ p x) (hp₀ : 0 ≤ p 0) (hm : ∀ x, |m x| ≤ 1)
    (hGaussian : ∀ x, 1 - m x ^ 2 ≤ D * Real.exp (-beta * (x / s) ^ 2))
    (hRatioHi : ∀ x, p x ≤ p 0 * Real.exp (G * |x|))
    (hContactInt : Integrable (fun x => (1 - m x ^ 2) * p x))
    (hContact : (∫ x : ℝ, (1 - m x ^ 2) * p x) = s ^ 2) :
    s ≤ gaussianTailCoefficient a D beta * p 0 := by
  let w : ℝ := beta / (2 * s ^ 2)
  have hw : 0 < w := by dsimp only [w]; positivity
  let F : ℝ := D * p 0 * Real.exp (a ^ 2 / (2 * beta))
  have hDom : Integrable (fun x : ℝ => F * Real.exp (-w * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hw).const_mul F
  have hGL : G ≤ a / s := (le_div_iff₀ hs).2 hGscale
  have hPt (x : ℝ) : (1 - m x ^ 2) * p x ≤ F * Real.exp (-w * x ^ 2) := by
    have hMSq : m x ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hm x) (2 : ℕ)
    have hLin : G * |x| ≤ a * |x / s| := by
      calc
        _ ≤ (a / s) * |x| := mul_le_mul_of_nonneg_right hGL (abs_nonneg x)
        _ = _ := by rw [abs_div, abs_of_pos hs]; ring
    have hPBound : p x ≤ p 0 * Real.exp (a * |x / s|) :=
      (hRatioHi x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hLin) hp₀)
    have hExp : Real.exp (-beta * (x / s) ^ 2) * Real.exp (a * |x / s|) ≤
        Real.exp (a ^ 2 / (2 * beta)) * Real.exp (-w * x ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have hScale : (beta / 2) * (x / s) ^ 2 = w * x ^ 2 := by
        dsimp only [w]
        field_simp [hs.ne'] <;> ring
      have he := gaussian_linear_exponent_bound a (x / s) hb
      rw [hScale] at he
      simpa only [sub_eq_add_neg, neg_mul] using he
    calc
      _ ≤ (D * Real.exp (-beta * (x / s) ^ 2)) * (p 0 * Real.exp (a * |x / s|)) :=
        mul_le_mul (hGaussian x) hPBound (hp x) (by positivity)
      _ = (D * p 0) * (Real.exp (-beta * (x / s) ^ 2) * Real.exp (a * |x / s|)) := by ring
      _ ≤ (D * p 0) * (Real.exp (a ^ 2 / (2 * beta)) * Real.exp (-w * x ^ 2)) :=
        mul_le_mul_of_nonneg_left hExp (mul_nonneg hD.le hp₀)
      _ = _ := by dsimp only [F]; ring
  have hRoot : Real.sqrt (Real.pi / w) = s * Real.sqrt (Real.pi / (beta / 2)) := by
    have hRadicand : Real.pi / w = s ^ 2 * (Real.pi / (beta / 2)) := by
      dsimp only [w]
      field_simp [hb.ne', hs.ne'] <;> ring
    rw [hRadicand, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs, abs_of_pos hs]
  have hI : s ^ 2 ≤ (gaussianTailCoefficient a D beta * p 0) * s := by
    calc
      _ = ∫ x : ℝ, (1 - m x ^ 2) * p x := hContact.symm
      _ ≤ ∫ x : ℝ, F * Real.exp (-w * x ^ 2) := integral_mono hContactInt hDom hPt
      _ = _ := by
        rw [integral_const_mul, integral_gaussian, hRoot]
        dsimp only [F, gaussianTailCoefficient]
        ring
  apply (mul_le_mul_iff_of_pos_right hs).1
  simpa only [pow_two] using hI

def centralWidth (L : ℝ) : ℝ := 1 / (2 * L)

def centerUpperFactor (a L : ℝ) : ℝ :=
  (3 / 4) * (centralWidth L) * ratioCoreFloor a (centralWidth L)

theorem centerUpperFactor_pos (a : ℝ) {L : ℝ} (hL : 0 < L) : 0 < centerUpperFactor a L := by
  dsimp [centerUpperFactor, centralWidth, ratioCoreFloor]
  positivity

/-- Actual upper central-density order: on a uniform interval of length
d*s, FTC and the input A≤L/s give m≤1/2, so the contact integral controls p(0). -/
theorem center_upper_from_derivative_contact
    (t s G a L : ℝ) (p m A : ℝ → ℝ)
    (ht : (1 : ℝ) / 2 ≤ t) (hs : 0 < s) (hsOne : s ≤ 1)
    (hG : 0 ≤ G) (hGscale : G * s ≤ a) (hL : 0 < L) (hp : ∀ x, 0 ≤ p x)
    (hm₀ : m 0 = 0) (hmPos : ∀ x, 0 ≤ x → 0 ≤ m x) (hm : ∀ x, |m x| ≤ 1)
    (hA : Continuous A) (hDerivative : ∀ x, HasDerivAt m (A x) x)
    (hAupper : ∀ x, A x ≤ L / s)
    (hRatio : ∀ x, Real.exp (-x ^ 2 / (2 * t) - G * |x|) * p 0 ≤ p x)
    (hContactInt : Integrable (fun x => (1 - m x ^ 2) * p x))
    (hContact : (∫ x : ℝ, (1 - m x ^ 2) * p x) = s ^ 2) :
    centerUpperFactor a L * p 0 ≤ s := by
  let d : ℝ := centralWidth L
  have hd : 0 < d := by dsimp [d, centralWidth]; positivity
  let ell : ℝ := d * s
  have he : 0 < ell := mul_pos hd hs
  let q : ℝ := ratioCoreFloor a d * p 0
  have hLo (x : ℝ) (hx : x ∈ Icc 0 ell) : q ≤ p x := by
    have hAbs : |x| ≤ d * s := by rw [abs_of_nonneg hx.1]; exact hx.2
    exact density_ratio_floor_on_scaled_core t s G a d p ht hs hsOne hG hGscale hd.le
      (hp 0) hRatio x hAbs
  have hM (x : ℝ) (hx : x ∈ Icc 0 ell) : m x ≤ 1 / 2 := by
    have hI : IntervalIntegrable A volume 0 x := hA.intervalIntegrable 0 x
    have hFTC : (∫ u in (0 : ℝ)..x, A u) = m x - m 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hDerivative u) hI
    rw [hm₀, sub_zero] at hFTC
    calc
      m x = ∫ u in (0 : ℝ)..x, A u := hFTC.symm
      _ ≤ ∫ _ in (0 : ℝ)..x, L / s := intervalIntegral.integral_mono_on hx.1 hI
        intervalIntegrable_const (fun u _ => hAupper u)
      _ = x * (L / s) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ ell * (L / s) := mul_le_mul_of_nonneg_right hx.2 (div_nonneg hL.le hs.le)
      _ = 1 / 2 := by dsimp [ell, d, centralWidth]; field_simp [hL.ne', hs.ne'] <;> ring
  have hLoc (x : ℝ) (hx : x ∈ Icc 0 ell) : (3 / 4) * q ≤ (1 - m x ^ 2) * p x := by
    have hSq : m x ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (hmPos x hx.1) (hM x hx) 2
    have hLoss : (3 / 4 : ℝ) ≤ 1 - m x ^ 2 := by norm_num at hSq; linarith
    calc
      _ ≤ (3 / 4) * p x := mul_le_mul_of_nonneg_left (hLo x hx) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right hLoss (hp x)
  have hP : (∫ _ in (0 : ℝ)..ell, (3 / 4) * q) ≤
      ∫ x in (0 : ℝ)..ell, (1 - m x ^ 2) * p x :=
    intervalIntegral.integral_mono_on he.le intervalIntegrable_const
      hContactInt.intervalIntegrable hLoc
  have hFull : (∫ x in (0 : ℝ)..ell, (1 - m x ^ 2) * p x) ≤ s ^ 2 := by
    rw [intervalIntegral.integral_of_le he.le, ← hContact]
    refine setIntegral_le_integral hContactInt (Filter.Eventually.of_forall fun x => ?_)
    have hSq : m x ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hm x) (2 : ℕ)
    exact mul_nonneg (sub_nonneg.2 hSq) (hp x)
  have hComb := hP.trans hFull
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hComb
  have hRepack : ell * ((3 / 4) * q) = (centerUpperFactor a L * p 0) * s := by
    dsimp only [ell, d, q, centerUpperFactor]
    ring
  rw [hRepack] at hComb
  apply (mul_le_mul_iff_of_pos_right hs).1
  simpa only [pow_two] using hComb

/-- The density floor needed for the lower gamma proof, now obtained from
the actual p(0) estimate and the original lower density ratio. -/
theorem core_density_floor_from_center
    (t s G a K C : ℝ) (p : ℝ → ℝ)
    (ht : (1 : ℝ) / 2 ≤ t) (hs : 0 < s) (hsOne : s ≤ 1)
    (hG : 0 ≤ G) (hGscale : G * s ≤ a) (hK : 0 ≤ K) (hC : 0 < C)
    (hp₀ : 0 ≤ p 0) (hCenter : s ≤ C * p 0)
    (hRatio : ∀ x, Real.exp (-x ^ 2 / (2 * t) - G * |x|) * p 0 ≤ p x)
    (x : ℝ) (hx : |x| ≤ K * s) : (ratioCoreFloor a K / C) * s ≤ p x := by
  have hP : s / C ≤ p 0 := (div_le_iff₀ hC).2 (by simpa only [mul_comm] using hCenter)
  calc
    _ = ratioCoreFloor a K * (s / C) := by ring
    _ ≤ ratioCoreFloor a K * p 0 :=
      mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
    _ ≤ _ := density_ratio_floor_on_scaled_core t s G a K p ht hs hsOne hG hGscale hK hp₀ hRatio x hx

end SKPankovContact

#print axioms SKPankovContact.center_lower_from_gaussian_contact
#print axioms SKPankovContact.center_upper_from_derivative_contact
#print axioms SKPankovContact.core_density_floor_from_center
