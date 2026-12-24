import CriticalRange.CriticalDyadicRows
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The verified unit-scale critical row, rescaled to the literal
parameter aperture. No Gaussian, occupation or cover premise is used. -/

open MeasureTheory
open scoped ENNReal

namespace CriticalRange
noncomputable section

private theorem hly_aperture_kernel_multiplier {N : ℕ} {K u : ℝ}
    (hK : 0 ≤ K) (hu : 0 ≤ u) (x y : ParameterEuclidean N) :
    criticalSmallBallKernel N (K*u) x y ≤
      ENNReal.ofReal (1+K) * criticalSmallBallKernel N u x y := by
  unfold criticalSmallBallKernel
  by_cases he : dist y x = 0
  · simp only [he, if_true, mul_one]
    simpa only [ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 1+K by linarith)
  · simp only [he, if_false]
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 1+K)]
    apply ENNReal.ofReal_le_ofReal
    let a := u / (dist y x)^N
    have ha : 0 ≤ a := div_nonneg hu (pow_nonneg dist_nonneg _)
    have hKa : K*u / (dist y x)^N = K*a := by
      dsimp only [a]
      ring
    rw [hKa]
    change min 1 (K*a) ≤ (1+K)*min 1 a
    by_cases h : a ≤ 1
    · rw [min_eq_right h]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_right (by linarith) ha)
    · rw [min_eq_left (le_of_not_ge h)]
      exact (min_le_left _ _).trans (by linarith)

/-- The literal archived capped kernel has its normalized row bounded
at the actual aperture R = r^β, not at a fixed radius. The center is
arbitrary, as required by the archived ordered factorial theorem. A
positive β-gap times L is retained linearly in the result. -/
theorem hly_critical_gamma_zero_normalized_aperture_row {N d : ℕ}
    {H β L K : ℝ} (hH : 0 < H) (hDim : H*(d : ℝ) = (N : ℝ))
    (hK : 0 ≤ K) (hGate : 1 ≤ (1/H-β)*L) (t y : ParameterEuclidean N) :
    let r := Real.exp (-L)
    let D := Metric.closedBall t (r^β)
    let B := (1+K)*(2+(2:ℝ)^N*(1+1/Real.log 2))
    (∫⁻ z, criticalSmallBallKernel N (K*r^d) y z ∂normalizedParameterVolume D) ≤
      parameterVolumeBallConstant D *
        ENNReal.ofReal (B*((1/H-β)*L)*r^d) := by
  let V := ParameterEuclidean N
  let g := (1/H-β)*L
  let r := Real.exp (-L)
  let R := r^β
  let D := Metric.closedBall t R
  let δ := Real.exp (-g)
  let M := 1+K
  let B₀ := 2+(2:ℝ)^N*(1+1/Real.log 2)
  let V₀ := parameterVolumeBallConstant D
  let ν := normalizedParameterVolume D
  let f : V → V := fun z => R⁻¹ • z
  let η := ν.map f
  change (∫⁻ z, criticalSmallBallKernel N (K*r^d) y z ∂ν) ≤
    V₀ * ENNReal.ofReal ((M*B₀)*g*r^d)

  have hr : 0 < r := Real.exp_pos _
  have hR : 0 < R := Real.rpow_pos_of_pos hr β
  have hδ : 0 < δ := Real.exp_pos _
  have hg₁ : (1 : ℝ) ≤ g := hGate
  have hδ₁ : δ ≤ 1 := by
    have hg : -g ≤ 0 := by linarith only [hg₁]
    simpa only [δ, Real.exp_zero] using (Real.exp_le_exp.2 hg)
  have hlog : Real.log (1/δ) = g := by
    dsimp only [δ]
    rw [one_div, Real.log_inv, Real.log_exp, neg_neg]
  have hprod : δ*R = Real.exp (-(L/H)) := by
    dsimp only [δ, g, R, r]
    rw [← Real.exp_mul, ← Real.exp_add]
    congr 1 <;> ring
  have hroot : δ^N * R^N = r^d := calc
    _ = (δ*R)^N := (mul_pow δ R N).symm
    _ = r^d := by
      rw [hprod]
      dsimp only [r]
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      rw [← hDim]
      field_simp [hH.ne'] <;> ring

  let κ := (volume : Measure V) (Metric.ball (0 : V) 1)
  have hκ₀ : κ ≠ 0 :=
    (Metric.measure_ball_pos (volume : Measure V) (0 : V) (by norm_num : (0:ℝ) < 1)).ne'
  have hκt : κ ≠ ∞ := measure_ball_ne_top
  have hR₀ : ENNReal.ofReal (R^N) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hR _)).ne'
  have hD : (volume : Measure V) D = κ * ENNReal.ofReal (R^N) := by
    change (volume : Measure V) (Metric.closedBall t R) = κ * ENNReal.ofReal (R^N)
    rw [Measure.addHaar_closedBall volume t hR.le, finrank_euclideanSpace_fin]
    change ENNReal.ofReal (R^N)*κ = κ * ENNReal.ofReal (R^N)
    exact mul_comm _ _
  have hD₀ : (volume : Measure V) D ≠ 0 := by rw [hD]; exact mul_ne_zero hκ₀ hR₀
  have hDt : (volume : Measure V) D ≠ ∞ := by rw [hD]; exact ENNReal.mul_ne_top hκt ENNReal.ofReal_ne_top
  have hV₀ : V₀ * ENNReal.ofReal (R^N) = 1 := by
    change (((volume : Measure V) D)⁻¹ * κ) * ENNReal.ofReal (R^N) = 1
    rw [mul_assoc, ← hD, ENNReal.inv_mul_cancel hD₀ hDt]
  letI : IsProbabilityMeasure ν := normalizedParameterVolume_probability D hD₀ hDt
  have hf : Measurable f := (continuous_const.smul continuous_id).measurable
  letI : IsProbabilityMeasure η := Measure.isProbabilityMeasure_map (μ := ν) hf.aemeasurable
  have hfd (u v : V) : dist (f u) (f v) = dist u v / R := by
    calc
      _ = ‖f u - f v‖ := dist_eq_norm_sub (f u) (f v)
      _ = ‖R⁻¹ • (u-v)‖ := by simp only [f, smul_sub]
      _ = _ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hR.le), dist_eq_norm]
        ring
  have hPre (a : V) (s : ℝ) : f ⁻¹' Metric.closedBall a s =
      Metric.closedBall (R • a) (R*s) := by
    have hfa : f (R • a) = a := by
      dsimp only [f]
      rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    ext z
    change dist (f z) a ≤ s ↔ dist z (R • a) ≤ R*s
    have hz : dist (f z) a = dist z (R • a)/R := by
      simpa only [hfa] using hfd z (R • a)
    rw [hz, div_le_iff₀ hR, mul_comm s R]
  have hη (a : V) (s : ℝ) (hs : 0 ≤ s) :
      η (Metric.closedBall a s) ≤ (1:ℝ≥0∞)*ENNReal.ofReal (s^N) := by
    change ν.map f (Metric.closedBall a s) ≤ _
    rw [Measure.map_apply hf (measurableSet_closedBall : MeasurableSet (Metric.closedBall a s)),
      hPre a s]
    calc
      _ ≤ V₀ * ENNReal.ofReal ((R*s)^N) :=
        normalizedParameterVolume_ball_growth D (R • a) (R*s) (mul_nonneg hR.le hs)
      _ = _ := by
        rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hR.le _), ← mul_assoc, hV₀]
  have hScore (a b : V) : criticalSmallBallKernel N (δ^N) (f a) (f b) =
      criticalSmallBallKernel N (r^d) a b := by
    unfold criticalSmallBallKernel
    rw [hfd]
    by_cases h : dist b a = 0
    · simp only [h, zero_div, if_true]
    · have h' : dist b a / R ≠ 0 := div_ne_zero h hR.ne'
      simp only [h, h', if_false]
      rw [div_pow, div_div_eq_mul_div, hroot]
  have hmeas (a : V) (j : ℝ) : Measurable (criticalSmallBallKernel N j a) :=
    (criticalSmallBallKernel_measurable N j).comp (measurable_const.prodMk measurable_id)
  have hI : (∫⁻ z, criticalSmallBallKernel N (δ^N) (f y) z ∂η) =
      ∫⁻ z, criticalSmallBallKernel N (r^d) y z ∂ν := by
    change (∫⁻ z, criticalSmallBallKernel N (δ^N) (f y) z ∂ν.map f) = _
    rw [lintegral_map (hmeas (f y) (δ^N)) hf]
    exact lintegral_congr (hScore y)

  have hg : 0 ≤ g := zero_le_one.trans hg₁
  have h₂ : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have hB₀ : 0 ≤ B₀ := by dsimp only [B₀]; positivity
  let A := g/Real.log 2+1
  have hA : 0 ≤ A := add_nonneg (div_nonneg hg h₂.le) zero_le_one
  have hDpow : 0 ≤ δ^N := pow_nonneg hδ.le _
  have hq := critical_row_logarithm N η 1 hη δ hδ hδ₁ (f y)
  rw [hI,hlog] at hq
  have hRead :
      (∫⁻ z, criticalSmallBallKernel N (r^d) y z ∂ν) ≤
        ENNReal.ofReal ((2+(2:ℝ)^N*A)*δ^N) := by
    calc
      _ ≤ ENNReal.ofReal (δ^N) + ENNReal.ofReal A *
            ENNReal.ofReal ((2:ℝ)^N * δ^N) + ENNReal.ofReal (δ^N) := by
        simpa only [A,one_mul] using hq
      _ = _ := by
        rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add hDpow (by positivity),
          ← ENNReal.ofReal_add (by positivity) hDpow]
        congr 1 <;> ring
  have hAz : A ≤ (1+1/Real.log 2)*g := by
    dsimp only [A]
    ring_nf
    linarith only [hg₁]
  have hScale : 2+(2:ℝ)^N*A ≤ B₀*g := calc
    _ ≤ 2*g + (2:ℝ)^N*((1+1/Real.log 2)*g) :=
      add_le_add (by linarith only [hg₁]) (mul_le_mul_of_nonneg_left hAz (by positivity))
    _ = _ := by dsimp only [B₀]; ring
  have hδV : ENNReal.ofReal (δ^N) = V₀ * ENNReal.ofReal (r^d) := calc
    _ = (V₀ * ENNReal.ofReal (R^N))*ENNReal.ofReal (δ^N) := by rw [hV₀,one_mul]
    _ = V₀ * (ENNReal.ofReal (δ^N)*ENNReal.ofReal (R^N)) := by ac_rfl
    _ = _ := by rw [← ENNReal.ofReal_mul hDpow, hroot]
  have hBase :
      (∫⁻ z, criticalSmallBallKernel N (r^d) y z ∂ν) ≤
        V₀ * ENNReal.ofReal (B₀*g*r^d) := by
    refine hRead.trans ((ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hScale hDpow)).trans_eq ?_)
    have hp : 0 ≤ B₀*g := mul_nonneg hB₀ hg
    calc
      ENNReal.ofReal (B₀*g*δ^N) =
          ENNReal.ofReal (B₀*g)*ENNReal.ofReal (δ^N) := ENNReal.ofReal_mul hp
      _ = V₀ * (ENNReal.ofReal (B₀*g)*ENNReal.ofReal (r^d)) := by rw [hδV]; ac_rfl
      _ = _ := by rw [← ENNReal.ofReal_mul hp]
  have hM : 0 ≤ M := by dsimp only [M]; linarith
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal M * criticalSmallBallKernel N (r^d) y z ∂ν :=
      lintegral_mono (hly_aperture_kernel_multiplier hK (pow_nonneg hr.le _) y)
    _ = ENNReal.ofReal M * (∫⁻ z, criticalSmallBallKernel N (r^d) y z ∂ν) :=
      lintegral_const_mul _ (hmeas y (r^d))
    _ ≤ ENNReal.ofReal M * (V₀ * ENNReal.ofReal (B₀*g*r^d)) := mul_le_mul_left' hBase _
    _ = _ := by
      rw [mul_left_comm, ← ENNReal.ofReal_mul hM]
      congr 2 <;> ring

end
end CriticalRange
