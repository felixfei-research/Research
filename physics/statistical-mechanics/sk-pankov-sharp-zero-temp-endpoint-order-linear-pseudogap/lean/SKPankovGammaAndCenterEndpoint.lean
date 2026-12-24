import SKPankovCenterDensityScale
import SKPankovCurvatureGammaLower

/-!
The actual §3 endpoint bounds for gamma and p_t(0), packaged without a
presupposed scale estimate. The original tanh/heat barriers, bridge density
ratios, fixed-time regularity with ∥A∥∞ ≤ L/s, and contact moment equalities
are exposed. No inverse-flow/terminal assertion, no derivative of gamma,
and no proof of those analytic PDE inputs is claimed in this adapter.
-/

noncomputable section
open Set MeasureTheory

namespace SKPankovContact

def gammaUpperScale : ℝ := max 1 (Real.sqrt gammaSquareConstant)

def gammaLowerScale (D beta b K L : ℝ) : ℝ :=
  (ratioCoreFloor gammaUpperScale K / gaussianTailCoefficient gammaUpperScale D beta) *
    b ^ 2 / (8 * K * L)

theorem gammaUpperScale_pos : 0 < gammaUpperScale :=
  zero_lt_one.trans_le (le_max_left _ _)

theorem gammaLowerScale_pos {D beta b K L : ℝ}
    (hD : 0 < D) (hb : 0 < beta) (hBarrier : 0 < b) (hK : 0 < K) (hL : 0 < L) :
    0 < gammaLowerScale D beta b K L := by
  unfold gammaLowerScale ratioCoreFloor
  exact div_pos (mul_pos (div_pos (Real.exp_pos _) (gaussianTailCoefficient_pos _ hD hb))
      (pow_pos hBarrier 2))
    (by positivity)

/-- Two-sided sharp gamma order and central density order at the same
actual centered time slice. The constants do not depend on t or on the
functions p,m,A,B, and no central density floor is an assumption.
The scale variable is s=√(1-t), imposed with its exact positive square. -/
theorem gamma_and_center_orders_from_original_contact_inputs
    (t s G D beta b K L : ℝ) (p m A B : ℝ → ℝ)
    (ht : (1 : ℝ) / 2 ≤ t) (hs : 0 < s) (hsOne : s ≤ 1) (hScale : s ^ 2 = 1 - t)
    (hG : 0 ≤ G) (hD : 0 < D) (hbeta : 0 < beta) (hb : 0 < b) (hK : 2 / b ≤ K)
    (hL : 0 < L) (hp : ∀ x, 0 ≤ p x) (hp₀ : 0 < p 0)
    (hm : ∀ x, |m x| ≤ 1) (hOdd : ∀ x, m (-x) = -m x) (hm₀ : m 0 = 0)
    (hA : Continuous A) (hB : Continuous B) (hConc : ConcaveOn ℝ (Ici 0) m)
    (hDerivative : ∀ x, HasDerivAt m (A x) x) (hDerivativeA : ∀ x, HasDerivAt A (B x) x)
    (hAUpper : ∀ x, A x ≤ L / s)
    (hTanh : ∀ x, 0 ≤ x → Real.tanh (G * x) ≤ m x)
    (hHeatValue : b ≤ m s)
    (hHeatDecay : ∀ x, 1 - m x ^ 2 ≤ D * Real.exp (-beta * (x / s) ^ 2))
    (hRatioLo : ∀ x, Real.exp (-x ^ 2 / (2 * t) - G * |x|) * p 0 ≤ p x)
    (hRatioHi : ∀ x, p x ≤ p 0 * Real.exp (G * |x|))
    (hIntContact : Integrable (fun x => (1 - m x ^ 2) * p x))
    (hIntA2 : Integrable (fun x => p x * A x ^ 2)) (hIntA3 : Integrable (fun x => p x * A x ^ 3))
    (hIntB2 : Integrable (fun x => p x * B x ^ 2))
    (hContact : (∫ x : ℝ, (1 - m x ^ 2) * p x) = 1 - t)
    (hContactA2 : (∫ x : ℝ, p x * A x ^ 2) = 1)
    (hContactB2 : (∫ x : ℝ, p x * B x ^ 2) = 2 * G * (∫ x : ℝ, p x * A x ^ 3)) :
    gammaLowerScale D beta b K L ≤ G * s ∧ G * s ≤ gammaUpperScale ∧
      centerUpperFactor gammaUpperScale L * p 0 ≤ s ∧
      s ≤ gaussianTailCoefficient gammaUpperScale D beta * p 0 := by
  have hKpos : 0 < K := (div_pos zero_lt_two hb).trans_le hK
  have hAUpperScale : G * s ≤ gammaUpperScale := by
    by_cases hLarge : 1 ≤ G
    · have hSq := gamma_square_contact_upper_large t G p m A ht hLarge hp hp₀ hm hOdd hm₀
        hA hDerivative hTanh hRatioLo hRatioHi hIntContact hIntA2 hContact hContactA2
      have hCoeff : 0 ≤ gammaSquareConstant := by
        unfold gammaSquareConstant
        exact div_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      have hScaledSq : (G * s) ^ 2 ≤ (Real.sqrt gammaSquareConstant) ^ 2 := by
        rw [mul_pow, hScale, Real.sq_sqrt hCoeff]
        exact hSq
      exact ((sq_le_sq₀ (mul_nonneg hG hs.le) (Real.sqrt_nonneg _)).mp hScaledSq).trans
        (le_max_right _ _)
    · have hSmall : G ≤ 1 := (lt_of_not_ge hLarge).le
      have hScaleSmall : G * s ≤ 1 := by
        simpa only [one_mul] using mul_le_mul hSmall hsOne hs.le zero_le_one
      exact hScaleSmall.trans (le_max_left _ _)
  have hContactScale : (∫ x : ℝ, (1 - m x ^ 2) * p x) = s ^ 2 := hContact.trans hScale.symm
  have hmPositive (x : ℝ) (hx : 0 ≤ x) : 0 ≤ m x := by
    have hT : 0 ≤ Real.tanh (G * x) := by
      have hz : 0 ≤ G * x := mul_nonneg hG hx
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      exact div_nonneg (div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))) (by norm_num))
        (Real.cosh_pos _).le
    exact hT.trans (hTanh x hx)
  have hCenterLo := center_lower_from_gaussian_contact s G gammaUpperScale D beta p m
    hs hAUpperScale hD hbeta hp hp₀.le hm hHeatDecay hRatioHi hIntContact hContactScale
  have hCenterHi := center_upper_from_derivative_contact t s G gammaUpperScale L p m A
    ht hs hsOne hG hAUpperScale hL hp hm₀ hmPositive hm hA hDerivative hAUpper hRatioLo
    hIntContact hContactScale
  let C : ℝ := gaussianTailCoefficient gammaUpperScale D beta
  let c : ℝ := ratioCoreFloor gammaUpperScale K / C
  have hC : 0 < C := gaussianTailCoefficient_pos _ hD hbeta
  have hc : 0 < c := div_pos (Real.exp_pos _) hC
  have hFloor (x : ℝ) (hx : x ∈ Icc 0 (K * s)) : c * s ≤ p x := by
    have hAbs : |x| ≤ K * s := by rw [abs_of_nonneg hx.1]; exact hx.2
    exact core_density_floor_from_center t s G gammaUpperScale K C p ht hs hsOne hG
      hAUpperScale hKpos.le hC hp₀.le hCenterLo hRatioLo x hAbs
  have hGL := gamma_times_scale_lower_from_curvature_contact s G K b c L p m A B
    hs hG hb hc hL hK hp hFloor hm₀ (fun x => (le_abs_self _).trans (hm x)) hHeatValue
    hConc hB hDerivative hDerivativeA hAUpper hIntA2 hIntA3 hIntB2 hContactA2 hContactB2
  exact ⟨hGL, hAUpperScale, hCenterHi, hCenterLo⟩

end SKPankovContact

#print axioms SKPankovContact.gamma_and_center_orders_from_original_contact_inputs
