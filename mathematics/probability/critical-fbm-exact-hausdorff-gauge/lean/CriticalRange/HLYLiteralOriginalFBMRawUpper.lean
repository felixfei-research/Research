import CriticalRange.PittFiniteSLNDSpectral
import CriticalRange.ActualJointOrderedAnchor
import CriticalRange.HLYBetaSensitiveVerifiedKernelApertureRow
import CriticalRange.HLYLiteralRootedOccupationTonelli
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Literal raw factorial upper from the actual original fBM law.

There is no smoothing or change of the measured spatial radius. The
closed hit bound is used with ε = r/2. Parameter normalization is
cancelled against the actual volume to the m-th power. -/

open MeasureTheory Function
open scoped ENNReal

namespace CriticalRange
noncomputable section

/-- The same normalized spectral Pitt constant works before choosing
the beta gap, scale, anchor or moment order. The only scale gate of this
upper estimate is 1 ≤ (1/H-β)*L. -/
theorem hly_literal_original_fbm_gamma_zero_raw_factorial_upper
    {Ω : Type} [MeasurableSpace Ω] {N d : ℕ} (hN : 0 < N)
    (P : Measure Ω) [IsProbabilityMeasure P]
    (x : Ω × ParameterEuclidean N → EuclideanSpace ℝ (Fin d)) (hx : Measurable x)
    {H : ℝ} (hH : 0 < H) (hH₁ : H < 1) (hDim : H * (d : ℝ) = (N : ℝ))
    (law : IsLiteralIsotropicFBMFiniteLaw P x H) :
    ∃ b : ℝ, 0 < b ∧ ∀ {β L : ℝ}, 1 ≤ (1 / H - β) * L →
      ∀ (t : ParameterEuclidean N) (m : ℕ),
        let r := Real.exp (-L)
        let D := Metric.closedBall t (r ^ β)
        (∫⁻ ω, (hlyLiteralAnchoredOccupation (volume.restrict D)
          (fun ω z => x (ω, z)) t r ω) ^ m ∂P) ≤
          (m.factorial : ℝ≥0∞) * (ENNReal.ofReal (b * ((1 / H - β) * L) * r ^ d)) ^ m := by
  classical
  obtain ⟨c, hc, hpitt⟩ := pitt_finite_scalar_slnd_euclidean_from_spectral hN hH hH₁
  let V := ParameterEuclidean N
  let K := (2 / Real.sqrt (2 * Real.pi * c)) ^ d
  let B := (1 + K) * (2 + (2 : ℝ) ^ N * (1 + 1 / Real.log 2))
  let μ : Measure V := volume
  let κ := μ (Metric.ball (0 : V) 1)
  let b := κ.toReal * B
  have hSqrt : 0 < Real.sqrt (2 * Real.pi * c) :=
    Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) Real.pi_pos) hc)
  have hK : 0 ≤ K := (pow_pos (div_pos (by norm_num) hSqrt) d).le
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hκ₀ : κ ≠ 0 :=
    (Metric.measure_ball_pos μ (0 : V) (by norm_num : (0 : ℝ) < 1)).ne'
  have hκt : κ ≠ ∞ := measure_ball_ne_top
  have hb : 0 < b := mul_pos (ENNReal.toReal_pos hκ₀ hκt) hB
  refine ⟨b, hb, ?_⟩
  intro β L hGate t m
  let g := (1 / H - β) * L
  let r := Real.exp (-L)
  let R := r ^ β
  let D := Metric.closedBall t R
  let M := μ D
  let ν := normalizedParameterVolume D
  let V₀ := parameterVolumeBallConstant D
  let A := V₀ * ENNReal.ofReal (B * g * r ^ d)
  let ε := r / 2
  let q : V → V → ℝ≥0∞ := criticalSmallBallKernel N (K * r ^ d)
  let X : Ω → V → EuclideanSpace ℝ (Fin d) := fun ω z => x (ω, z)
  change (∫⁻ ω, (hlyLiteralAnchoredOccupation (μ.restrict D) X t r ω) ^ m ∂P) ≤
    (m.factorial : ℝ≥0∞) * (ENNReal.ofReal (b * g * r ^ d)) ^ m

  have hr : 0 < r := Real.exp_pos _
  have hR : 0 < R := Real.rpow_pos_of_pos hr β
  have hε : 0 < ε := div_pos hr (by norm_num)
  have hεr : 2 * ε = r := by dsimp only [ε]; ring
  have hM₀ : M ≠ 0 := (Metric.measure_closedBall_pos μ t hR).ne'
  have hMt : M ≠ ∞ := (measure_closedBall_lt_top (μ := μ)).ne
  letI : IsProbabilityMeasure ν := normalizedParameterVolume_probability D hM₀ hMt
  have hX : Measurable (Function.uncurry X) := hx
  have hPitt : PittFiniteScalarSLND V H c := hpitt
  have hCoeff : literalCriticalKernelCoefficient d c ε = K * r ^ d := by
    unfold literalCriticalKernelCoefficient
    calc
      _ = ((4 / Real.sqrt (2 * Real.pi * c)) * ε) ^ d := (mul_pow _ _ _).symm
      _ = ((2 / Real.sqrt (2 * Real.pi * c)) * r) ^ d := by
        apply congrArg (fun a : ℝ => a ^ d)
        dsimp only [ε]
        ring
      _ = _ := mul_pow _ _ _

  have hq : Measurable (Function.uncurry q) := criticalSmallBallKernel_measurable N (K * r ^ d)
  have hrow (y : V) : (∫⁻ z, q y z ∂ν) ≤ A :=
    hly_critical_gamma_zero_normalized_aperture_row hH hDim hK hGate t y
  have hProb (z : Fin m → V) :
      P (hlyLiteralFixedSampleHit X t r z) ≤ orderedEnvelope q m [t] z := by
    have h := literal_fbm_critical_actual_ordered_probability P x hx H c ε law
      hH hc hε.le hDim hPitt t m z
    rw [hεr, hCoeff] at h
    simpa only [hlyLiteralFixedSampleHit, X, dist_eq_norm, q] using h
  have hFact :
      (∫⁻ ω, (hlyLiteralAnchoredOccupation ν X t r ω) ^ m ∂P) ≤
        (m.factorial : ℝ≥0∞) * A ^ m := by
    have hTon := hly_literal_anchored_occupation_moment_tonelli (I := Fin m)
      P ν X hX t r
    rw [Fintype.card_fin] at hTon
    rw [hTon]
    exact (lintegral_mono hProb).trans (single_anchor_factorial_product ν q hq hrow m t)

  have hVolumeRow : M * V₀ = κ := by
    change M * (M⁻¹ * κ) = κ
    rw [← mul_assoc, mul_comm M M⁻¹, ENNReal.inv_mul_cancel hM₀ hMt, one_mul]
  have hVScale : M * A = ENNReal.ofReal (b * g * r ^ d) := by
    calc
      _ = κ * ENNReal.ofReal (B * g * r ^ d) := by
        dsimp only [A]
        rw [← mul_assoc, hVolumeRow]
      _ = ENNReal.ofReal (κ.toReal * (B * g * r ^ d)) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hκt]
      _ = _ := by congr 1 <;> dsimp only [b] <;> ring
  have hOcc (ω : Ω) : hlyLiteralAnchoredOccupation (μ.restrict D) X t r ω =
      M * hlyLiteralAnchoredOccupation ν X t r ω := by
    let S := hlyLiteralAnchorHit X t r ω
    change (μ.restrict D) S = M * ((M⁻¹ : ℝ≥0∞) • μ.restrict D) S
    rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm M M⁻¹,
      ENNReal.inv_mul_cancel hM₀ hMt, one_mul]
  have hMtPow (n : ℕ) : M ^ n ≠ ∞ := by
    induction n with
    | zero => simp
    | succ j ih => rw [pow_succ]; exact ENNReal.mul_ne_top ih hMt
  have hRaw :
      (∫⁻ ω, (hlyLiteralAnchoredOccupation (μ.restrict D) X t r ω) ^ m ∂P) =
        M ^ m * (∫⁻ ω, (hlyLiteralAnchoredOccupation ν X t r ω) ^ m ∂P) := by
    simp_rw [hOcc, mul_pow]
    rw [lintegral_const_mul' _ _ (hMtPow m)]
  calc
    _ = M ^ m * (∫⁻ ω, (hlyLiteralAnchoredOccupation ν X t r ω) ^ m ∂P) := hRaw
    _ ≤ M ^ m * ((m.factorial : ℝ≥0∞) * A ^ m) := mul_le_mul_left' hFact _
    _ = (m.factorial : ℝ≥0∞) * (M * A) ^ m := by
      rw [mul_pow M A m]
      ac_rfl
    _ = _ := by rw [hVScale]

end
end CriticalRange
