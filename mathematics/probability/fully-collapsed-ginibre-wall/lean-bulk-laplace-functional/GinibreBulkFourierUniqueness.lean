import GinibreBulkMomentFourier
import Mathlib.MeasureTheory.Measure.CharacteristicFunction

open MeasureTheory Filter
open scoped FourierTransform Real ENNReal

namespace GinibreWall

theorem bulk_fourier_real_density_unique (f : ℝ → ℝ) (hf : Integrable f)
    (hz : 𝓕 (fun x : ℝ => (f x : ℂ)) = 0) : f =ᵐ[volume] 0 := by
  let a : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (f x)
  let b : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (-f x)
  have ha : AEMeasurable a volume := hf.aemeasurable.ennreal_ofReal
  have hb : AEMeasurable b volume := hf.neg.aemeasurable.ennreal_ofReal
  haveI hfa : IsFiniteMeasure (volume.withDensity a) := isFiniteMeasure_withDensity_ofReal hf.2
  haveI hfb : IsFiniteMeasure (volume.withDensity b) := isFiniteMeasure_withDensity_ofReal hf.neg.2
  have heq : volume.withDensity a = volume.withDensity b := by
    apply Measure.ext_of_charFun
    funext t
    rw [charFun_apply_real, charFun_apply_real,
      integral_withDensity_eq_integral_toReal_smul₀ ha (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)),
      integral_withDensity_eq_integral_toReal_smul₀ hb (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    let g : ℝ → ℂ := fun x => Complex.exp ((t:ℂ) * (x:ℂ) * Complex.I)
    have hIg : ∀ x, ‖g x‖ = 1 := by
      intro x
      dsimp [g]
      simp [Complex.norm_exp, ← Complex.ofReal_mul]
    have hmg : AEStronglyMeasurable g volume := by
      apply Continuous.aestronglyMeasurable
      dsimp [g]
      fun_prop
    have hone (u : ℝ → ℝ) (hu : Integrable u) :
        Integrable (fun x => (ENNReal.ofReal (u x)).toReal • g x) := by
      apply Integrable.mono hu.norm ((hu.aemeasurable.ennreal_ofReal.ennreal_toReal.aestronglyMeasurable).smul hmg)
      filter_upwards [] with x
      rw [norm_smul, hIg, mul_one, ENNReal.toReal_ofReal']
      simp only [Real.norm_eq_abs, abs_abs]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    apply sub_eq_zero.mp
    change (∫ x, (ENNReal.ofReal (f x)).toReal • g x) -
      (∫ x, (ENNReal.ofReal ((-f) x)).toReal • g x) = 0
    rw [← integral_sub (hone f hf) (hone (-f) hf.neg)]
    have hh := congrFun hz (-t / (2 * π))
    rw [Pi.zero_apply, Real.fourierIntegral_real_eq_integral_exp_smul] at hh
    rw [← hh]
    apply integral_congr_ae
    filter_upwards [] with x
    have harg : -2 * π * x * (-t / (2 * π)) = t * x := by
      field_simp [Real.pi_ne_zero]
    simp only [harg, Pi.neg_apply, Complex.ofReal_mul]
    change max (f x) 0 • g x - max (-f x) 0 • g x = g x * (f x : ℂ)
    rw [← sub_smul]
    have hdiff : max (f x) 0 - max (-f x) 0 = f x := by
      by_cases hx : 0 ≤ f x
      · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
      · rw [max_eq_right (le_of_not_ge hx), max_eq_left (by linarith), zero_sub, neg_neg]
    rw [hdiff, Complex.real_smul, mul_comm]
  have hD := (withDensity_eq_iff_of_sigmaFinite ha hb).1 heq
  filter_upwards [hD] with x hx
  change ENNReal.ofReal (f x) = ENNReal.ofReal (-f x) at hx
  have hR := congrArg ENNReal.toReal hx
  change max (f x) 0 = max (-f x) 0 at hR
  by_cases h : 0 ≤ f x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)] at hR
    exact hR
  · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith)] at hR
    change f x = 0
    linarith

#print axioms bulk_fourier_real_density_unique

end GinibreWall
