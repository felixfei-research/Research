import SKPankovGammaAndCenterEndpoint
import SKPankovThirdDerivativeGaussianMoment
import SKPankovGammaPrimeFromActualContactCurvature

/-!
The exact §4 gamma' sharp scale endpoint, attached to the already separate
§3 gamma/center theorem. This does not ask for a bound on any cubic,
quartic or third-derivative moment: all three are obtained in the imported
proofs. The analytic Gaussian spatial profile for D and OpenAI's exact
differentiated contact and fixed-minimizer coercivity laws are the inputs
that remain, besides the §3 estimates and its density bridge ratio.
-/

noncomputable section
open Set MeasureTheory

namespace SKPankovContact

def gammaPrimeCoreDensityCoeff (D0 beta : ℝ) : ℝ :=
  ratioCoreFloor gammaUpperScale 1 / gaussianTailCoefficient gammaUpperScale D0 beta

def gammaPrimeLowerScale (D0 beta b K L : ℝ) : ℝ :=
  gammaLowerScale D0 beta b K L ^ 2 * (gammaPrimeCoreDensityCoeff D0 beta * b ^ 4) / (2000 * L)

def gammaPrimeUpperScale (D0 beta b L betaD LD : ℝ) : ℝ :=
  (thirdDerivativeMomentConstant gammaUpperScale (centerUpperFactor gammaUpperScale L)⁻¹ betaD LD +
    6 * gammaUpperScale ^ 2 * L ^ 2) / (2 * (gammaPrimeCoreDensityCoeff D0 beta * b ^ 3))

theorem gammaPrimeCoreDensityCoeff_pos {D0 beta : ℝ} (hD0 : 0 < D0) (hbeta : 0 < beta) :
    0 < gammaPrimeCoreDensityCoeff D0 beta :=
  div_pos (Real.exp_pos _) (gaussianTailCoefficient_pos _ hD0 hbeta)

theorem gammaPrimeLowerScale_pos {D0 beta b K L : ℝ}
    (hD0 : 0 < D0) (hbeta : 0 < beta) (hb : 0 < b) (hK : 0 < K) (hL : 0 < L) :
    0 < gammaPrimeLowerScale D0 beta b K L :=
  div_pos (mul_pos (pow_pos (gammaLowerScale_pos hD0 hbeta hb hK hL) 2)
    (mul_pos (gammaPrimeCoreDensityCoeff_pos hD0 hbeta) (pow_pos hb 4))) (by positivity)

/-- The actual explicit leading power s⁻³ in §4, where s=√(1-t).
Consume the literal conjunction proved by the §3 endpoint, not a fresh
user-supplied cubic, quartic, or D² expectation. No slope limit or final
pseudogap statement is asserted. -/
theorem gamma_prime_sharp_endpoint_after_actual_gamma_and_center
    (t s G Gp D0 beta b K L betaD LD : ℝ) (p m A B D : ℝ → ℝ)
    (ht : (1 : ℝ) / 2 ≤ t) (hs : 0 < s) (hsOne : s ≤ 1)
    (hD0 : 0 < D0) (hbeta : 0 < beta) (hb : 0 < b) (hK : 0 < K) (hL : 0 < L)
    (hbetaD : 0 < betaD) (hLD : 0 < LD) (hG : 0 ≤ G)
    (hCore : gammaLowerScale D0 beta b K L ≤ G * s ∧ G * s ≤ gammaUpperScale ∧
      centerUpperFactor gammaUpperScale L * p 0 ≤ s ∧
      s ≤ gaussianTailCoefficient gammaUpperScale D0 beta * p 0)
    (hp : ∀ x, 0 ≤ p x)
    (hRatioLo : ∀ x, Real.exp (-x ^ 2 / (2 * t) - G * |x|) * p 0 ≤ p x)
    (hRatioHi : ∀ x, p x ≤ p 0 * Real.exp (G * |x|))
    (hm₀ : m 0 = 0) (hHeat : b ≤ m s)
    (hA : Continuous A) (hApos : ∀ x, 0 ≤ A x) (hAhi : ∀ x, A x ≤ L / s)
    (hDeriv : ∀ x, HasDerivAt m (A x) x)
    (hGaussianD : ∀ x, |D x| ≤ LD / s ^ 3 * Real.exp (-betaD * (x / s) ^ 2))
    (hI2 : Integrable (fun x => p x * A x ^ 2)) (hI3 : Integrable (fun x => p x * A x ^ 3))
    (hI4 : Integrable (fun x => p x * A x ^ 4)) (hID : Integrable (fun x => p x * D x ^ 2))
    (hContactA2 : (∫ x : ℝ, p x * A x ^ 2) = 1)
    (hIdentity : 2 * Gp * (∫ x : ℝ, p x * A x ^ 3) =
      (∫ x : ℝ, p x * D x ^ 2) - 12 * G * (∫ x : ℝ, p x * (A x * B x ^ 2)) +
        6 * G ^ 2 * (∫ x : ℝ, p x * A x ^ 4))
    (hCoercive : G ^ 2 * (∫ x : ℝ, p x * A x ^ 4) / 1000 ≤
      2 * Gp * (∫ x : ℝ, p x * A x ^ 3)) :
    gammaPrimeLowerScale D0 beta b K L ≤ Gp * s ^ 3 ∧
      Gp * s ^ 3 ≤ gammaPrimeUpperScale D0 beta b L betaD LD := by
  let c : ℝ := gammaPrimeCoreDensityCoeff D0 beta
  have hc : 0 < c := gammaPrimeCoreDensityCoeff_pos hD0 hbeta
  have hCenterC := gaussianTailCoefficient_pos gammaUpperScale hD0 hbeta
  have hpCore (x : ℝ) (hx : x ∈ Icc 0 s) : c * s ≤ p x := by
    have hAbs : |x| ≤ 1 * s := by rw [abs_of_nonneg hx.1, one_mul]; exact hx.2
    exact core_density_floor_from_center t s G gammaUpperScale 1 _ p ht hs hsOne hG
      hCore.2.1 zero_le_one hCenterC (hp 0) hCore.2.2.2 hRatioLo x hAbs
  have hD2 := third_derivative_moment_from_original_ratio s G gammaUpperScale
    (centerUpperFactor gammaUpperScale L) betaD LD p D hs (centerUpperFactor_pos _ hL) hbetaD hLD
    hp hCore.2.2.1 hCore.2.1 hRatioHi hGaussianD hID
  exact gamma_prime_times_scale_cube_from_original_moment_inputs s G Gp
    (gammaLowerScale D0 beta b K L) gammaUpperScale b c L
    (thirdDerivativeMomentConstant gammaUpperScale (centerUpperFactor gammaUpperScale L)⁻¹ betaD LD)
    p m A B D hs (gammaLowerScale_pos hD0 hbeta hb hK hL) hb hc hL
    hCore.1 hCore.2.1 hp hpCore hm₀ hHeat hA hApos hAhi hDeriv hI2 hI3 hI4 hContactA2
    hD2 hIdentity hCoercive

end SKPankovContact

#print axioms SKPankovContact.gamma_prime_sharp_endpoint_after_actual_gamma_and_center
