import GWEntropyIntegral

open scoped BigOperators ENNReal NNReal
open MeasureTheory Filter Set
noncomputable section
namespace GWCover

theorem entropy_integral_normalized (N : ℝ→ℝ) (hN0 : ∀ v,0≤N v) (hN : Antitone N)
    (Z : ℝ) (hZ : 0≤Z)
    (hscale : ∀ j : ℕ, N ((1/4:ℝ)^j)≤32^j*Z)
    (D : ℝ) (hD : 1≤D)
    (hi : IntervalIntegrable (entropyIntegrand N) volume 0 1)
    (hDInt : IntervalIntegrable (entropyIntegrand N) volume 1 (Real.sqrt D)) :
    (∫ u in (0:ℝ)..Real.sqrt D, entropyIntegrand N u) ≤
      Real.log 32 + 1 + logSlope + D + 2*Real.log (1+Z) := by
  have h1 : 1≤Real.sqrt D := by
    simpa using Real.sqrt_le_sqrt hD
  have hsmall := entropy_integral_small_scales N hN0 hN Z hZ hscale hi
  have hNZ : N 1≤Z := by simpa using hscale 0
  have hlog : 0≤Real.log (1+Z) := Real.log_nonneg (by linarith)
  let g := Real.sqrt (Real.log (1+Z))
  have hge : 0≤g := Real.sqrt_nonneg _
  have hbig : (∫ u in (1:ℝ)..Real.sqrt D, entropyIntegrand N u) ≤ D+Real.log (1+Z) := by
    have hUpper : (∫ u in (1:ℝ)..Real.sqrt D, entropyIntegrand N u) ≤
        ∫ _ in (1:ℝ)..Real.sqrt D, g := by
      apply intervalIntegral.integral_mono_on h1 hDInt intervalIntegrable_const
      intro u hu
      unfold entropyIntegrand g
      apply Real.sqrt_le_sqrt
      apply Real.log_le_log (by have := hN0 (u^2); linarith)
      have hs : 1≤u^2 := by nlinarith [hu.1,sq_nonneg (u-1)]
      linarith [(hN hs).trans hNZ]
    rw [intervalIntegral.integral_const] at hUpper
    have hS := Real.sq_sqrt hlog
    have hT := Real.sq_sqrt (show 0≤D by linarith)
    change g^2=Real.log (1+Z) at hS
    exact hUpper.trans (by
      simp only [smul_eq_mul]
      nlinarith [sq_nonneg (Real.sqrt D-g)])
  rw [←intervalIntegral.integral_add_adjacent_intervals hi hDInt]
  linarith

theorem log_pow_affine {Z c : ℝ} (hZ : 0≤Z) (hc : 0≤c) (q : ℕ) :
    (c+Real.log (1+Z))^q ≤ q.factorial * Real.exp c * (1+Z) := by
  have hh : 0≤c+Real.log (1+Z) := add_nonneg hc (Real.log_nonneg (by linarith))
  have h := (div_le_iff₀ (by positivity : (q.factorial:ℝ)>0)).mp
    (Real.pow_div_factorial_le_exp (c+Real.log (1+Z)) hh q)
  rw [Real.exp_add,Real.exp_log (by linarith : 0<1+Z)] at h
  exact h.trans_eq (by ring)

/-- Integrable logarithmic envelope of the normalized Dudley functional, evaluated
against an arbitrary tree law once its normalized scale-count budget is supplied. -/
theorem lintegral_log_envelope {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω→ℝ) (hZ : ∀ x,0≤Z x) (hZm : AEMeasurable Z μ)
    (C : ℝ≥0∞) (hC : (∫⁻ x,ENNReal.ofReal (Z x) ∂μ)≤C)
    (c : ℝ) (hc : 0≤c) (q : ℕ) :
    (∫⁻ x, ENNReal.ofReal ((c+Real.log (1+Z x))^q) ∂μ) ≤
      ENNReal.ofReal (q.factorial * Real.exp c)*(1+C) := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal ((q.factorial * Real.exp c)*(1+Z x)) ∂μ :=
      lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (log_pow_affine (hZ x) hc q)
    _ = ENNReal.ofReal (q.factorial * Real.exp c)*(∫⁻ x, 1+ENNReal.ofReal (Z x) ∂μ) := by
      simp_rw [ENNReal.ofReal_mul (show 0≤q.factorial*Real.exp c by positivity),
        ENNReal.ofReal_add (show (0:ℝ)≤1 by norm_num) (hZ _),ENNReal.ofReal_one]
      rw [lintegral_const_mul'' _ (aemeasurable_const.add (hZm.ennreal_ofReal))]
    _ ≤ _ := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
      exact mul_le_mul_left' (add_le_add_left hC 1) _

#print axioms entropy_integral_normalized
#print axioms lintegral_log_envelope
end GWCover
