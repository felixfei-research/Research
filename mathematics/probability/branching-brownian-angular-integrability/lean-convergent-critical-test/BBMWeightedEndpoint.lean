import BBMSpineThreeBlock
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
open Set MeasureTheory Filter
open scoped ENNReal
namespace BBMConvergent

noncomputable def gapWeight (q p z : ℝ) : ℝ :=
  Real.exp (-q*z)*(1+z)^p

noncomputable def spineWeight (g : ℝ→ℝ) (q p s z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (q*g s)*gapWeight q p z)

noncomputable def zMoment (q₀ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z,ENNReal.ofReal (z*Real.exp (-q₀*z)*(1+z)^2) ∂positiveGapMeasure

theorem gapWeight_dominated {q₀ q p z : ℝ} (hq : q₀≤q) (hp : p≤2) (hz : 0≤z) :
    gapWeight q p z ≤ Real.exp (-q₀*z)*(1+z)^2 := by
  unfold gapWeight
  have hE := Real.exp_le_exp.2 (show -q*z≤ -q₀*z by nlinarith only [mul_le_mul_of_nonneg_right hq hz])
  have hP := Real.rpow_le_rpow_of_exponent_le (show 1≤1+z by linarith) hp
  exact mul_le_mul hE (by simpa using hP) (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le

theorem zMoment_finite {q₀ : ℝ} (hq : 0<q₀) : zMoment q₀≠⊤ := by
  have hin (n : ℝ) (hn : -1<n) :
      Integrable (fun x : ℝ => x^n*Real.exp (-q₀*x)) positiveGapMeasure := by
    simpa [positiveGapMeasure] using
      integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := q₀) hn le_rfl hq
  have h1 := hin 1 (by norm_num)
  have h2 := (hin 2 (by norm_num)).const_mul 2
  have h3 := hin 3 (by norm_num)
  have h : Integrable (fun z : ℝ => z*Real.exp (-q₀*z)*(1+z)^2) positiveGapMeasure := by
    convert (h1.add h2).add h3 using 1
    funext z
    simp only [Pi.add_apply,Real.rpow_one,Real.rpow_two,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
    ring
  have hp : ∀ᵐ z ∂positiveGapMeasure, 0≤z*Real.exp (-q₀*z)*(1+z)^2 := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with z hz
    exact mul_nonneg (mul_nonneg hz.le (Real.exp_pos _).le) (sq_nonneg _)
  rw [zMoment,← ofReal_integral_eq_lintegral_ofReal h hp]
  exact ENNReal.ofReal_ne_top

theorem weighted_long_endpoint {g : ℝ→ℝ} {m : Measure ℝ} {s C q₀ q p : ℝ}
    (hC : 0≤C) (hs : 0<s) (hq : q₀≤q) (hp : p≤2)
    (hd : m≤positiveGapMeasure.withDensity (fun z => ENNReal.ofReal (C*z*s^(-(3/2:ℝ))))) :
    ∫⁻ z,spineWeight g q p s z ∂m ≤
      ENNReal.ofReal (C*s^(-(3/2:ℝ))*Real.exp (q*g s))*zMoment q₀ := by
  have hm : Measurable (spineWeight g q p s) := by
    unfold spineWeight gapWeight
    fun_prop
  refine (lintegral_mono' hd le_rfl).trans ?_
  rw [lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) hm.aemeasurable,
    zMoment,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0:ℝ)) measurableSet_Ioi] with z hz
  have hz0 : 0≤z := hz.le
  unfold spineWeight
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := gapWeight_dominated hq hp hz0
  nlinarith only [mul_le_mul_of_nonneg_left h
    (show 0≤C*z*s^(-(3/2:ℝ))*Real.exp (q*g s) by positivity)]

end BBMConvergent
