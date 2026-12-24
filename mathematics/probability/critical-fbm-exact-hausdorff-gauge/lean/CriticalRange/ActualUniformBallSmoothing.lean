import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Actual Euclidean uniform-ball smoothing. It retains the normalized
kernel, its Tonelli pairing and mass, and the geometric transfer from
the truncated occupation density to the actual centered maximal
operator. No maximal inequality or stochastic moment is assumed here. -/

open Set MeasureTheory
open scoped ENNReal

namespace CriticalRange
noncomputable section

abbrev CriticalSpatial (d : ℕ) := EuclideanSpace ℝ (Fin d)

def criticalBallVolume (d : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  (volume : Measure (CriticalSpatial d)) (Metric.ball 0 ε)

theorem critical_ball_volume_pos (d : ℕ) {ε : ℝ} (hε : 0<ε) :
    0<criticalBallVolume d ε := Metric.measure_ball_pos (volume : Measure (CriticalSpatial d)) 0 hε

theorem critical_ball_volume_ne_top (d : ℕ) (ε : ℝ) :
    criticalBallVolume d ε ≠ ∞ := measure_ball_ne_top

theorem critical_ball_volume_at_center (d : ℕ) (z : CriticalSpatial d) (ε : ℝ) :
    volume (Metric.ball z ε) = criticalBallVolume d ε :=
  Measure.addHaar_ball_center volume z ε

theorem critical_ball_volume_scale (d : ℕ) (z : CriticalSpatial d) {r : ℝ} (hr : 0<r) :
    volume (Metric.ball z r) = ENNReal.ofReal (r^d)*criticalBallVolume d 1 := by
  simpa only [criticalBallVolume,finrank_euclideanSpace,Fintype.card_fin]
    using Measure.addHaar_ball_of_pos volume z hr

def actualUniformBallKernel (d : ℕ) (ε : ℝ)
    (p : CriticalSpatial d × CriticalSpatial d) : ℝ≥0∞ :=
  if dist p.1 p.2 < ε then (criticalBallVolume d ε)⁻¹ else 0

theorem actual_uniform_ball_kernel_measurable (d : ℕ) (ε : ℝ) :
    Measurable (actualUniformBallKernel d ε) :=
  Measurable.ite (measurableSet_lt measurable_dist measurable_const)
    measurable_const measurable_const

theorem actual_uniform_ball_kernel_section (d : ℕ) (ε : ℝ) (w : CriticalSpatial d) :
    (fun z => actualUniformBallKernel d ε (z,w)) =
      (Metric.ball w ε).indicator (fun _ => (criticalBallVolume d ε)⁻¹) := by
  funext z
  by_cases h : dist z w < ε <;> simp [actualUniformBallKernel,Metric.mem_ball,h]

theorem actual_uniform_ball_kernel_mass (d : ℕ) {ε : ℝ} (hε : 0<ε) (w : CriticalSpatial d) :
    (∫⁻ z, actualUniformBallKernel d ε (z,w) ∂volume) = 1 := by
  rw [actual_uniform_ball_kernel_section,lintegral_indicator_const measurableSet_ball,
    critical_ball_volume_at_center]
  exact ENNReal.inv_mul_cancel (critical_ball_volume_pos d hε).ne'
    (critical_ball_volume_ne_top d ε)

def actualBallSmoothedDensity (d : ℕ) (μ : Measure (CriticalSpatial d)) (ε : ℝ)
    (z : CriticalSpatial d) : ℝ≥0∞ :=
  ∫⁻ w, actualUniformBallKernel d ε (z,w) ∂μ

theorem actual_ball_smoothed_measurable (d : ℕ) (μ : Measure (CriticalSpatial d)) [SFinite μ]
    (ε : ℝ) : Measurable (actualBallSmoothedDensity d μ ε) :=
  (actual_uniform_ball_kernel_measurable d ε).lintegral_prod_right'

theorem actual_ball_smoothed_mass_ratio (d : ℕ) (μ : Measure (CriticalSpatial d)) (ε : ℝ)
    (z : CriticalSpatial d) :
    actualBallSmoothedDensity d μ ε z = μ (Metric.ball z ε) / criticalBallVolume d ε := by
  have hs : (fun w => actualUniformBallKernel d ε (z,w)) =
      (Metric.ball z ε).indicator (fun _ => (criticalBallVolume d ε)⁻¹) := by
    funext w
    rw [← actual_uniform_ball_kernel_section d ε z]
    simp only [actualUniformBallKernel,dist_comm z w]
  rw [actualBallSmoothedDensity,hs,lintegral_indicator_const measurableSet_ball]
  simp only [div_eq_mul_inv,mul_comm]

/-- The exact convolution pairing, including nonnegative extended
integrands and the two different measures in the correct order. -/
theorem actual_ball_smoothed_weighted (d : ℕ) (μ : Measure (CriticalSpatial d)) [SFinite μ]
    (ε : ℝ) (F : CriticalSpatial d → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ z, F z*actualBallSmoothedDensity d μ ε z ∂volume) =
      ∫⁻ w, ∫⁻ z, F z*actualUniformBallKernel d ε (z,w) ∂volume ∂μ := by
  have hk := actual_uniform_ball_kernel_measurable d ε
  have hprod : Measurable (fun p : CriticalSpatial d × CriticalSpatial d =>
      F p.1*actualUniformBallKernel d ε p) := (hF.comp measurable_fst).mul hk
  calc
    _ = ∫⁻ z, ∫⁻ w, F z*actualUniformBallKernel d ε (z,w) ∂μ ∂volume := by
      refine lintegral_congr (fun z => ?_)
      exact (lintegral_const_mul _ (hk.comp measurable_prodMk_left)).symm
    _ = _ := lintegral_lintegral_swap hprod.aemeasurable

theorem actual_ball_smoothed_total_mass (d : ℕ) (μ : Measure (CriticalSpatial d)) [SFinite μ]
    {ε : ℝ} (hε : 0<ε) : (∫⁻ z, actualBallSmoothedDensity d μ ε z ∂volume) = μ univ := by
  calc
    _ = ∫⁻ w, ∫⁻ z, actualUniformBallKernel d ε (z,w) ∂volume ∂μ := by
      simpa only [one_mul] using
        actual_ball_smoothed_weighted d μ ε (fun _ => 1) measurable_const
    _ = _ := by simp only [actual_uniform_ball_kernel_mass d hε,lintegral_const,one_mul]

theorem actual_ball_smoothed_uniform_bound (d : ℕ) (μ : Measure (CriticalSpatial d))
    {ε : ℝ} (z : CriticalSpatial d) :
    actualBallSmoothedDensity d μ ε z ≤ μ univ / criticalBallVolume d ε := by
  rw [actual_ball_smoothed_mass_ratio]
  exact ENNReal.div_le_div_right (measure_mono (subset_univ _)) _

theorem critical_measurable_centered_ball_lintegral (d : ℕ)
    (μ : Measure (CriticalSpatial d)) [SFinite μ] (F : CriticalSpatial d → ℝ≥0∞)
    (hF : Measurable F) (r : ℝ) :
    Measurable (fun y => ∫⁻ z in Metric.ball y r, F z ∂μ) := by
  let S : Set (CriticalSpatial d × CriticalSpatial d) := {p | dist p.2 p.1 < r}
  have hS : MeasurableSet S :=
    measurableSet_lt (measurable_dist.comp measurable_swap) measurable_const
  have h := ((hF.comp measurable_snd).indicator hS).lintegral_prod_right' (ν := μ)
  convert h using 1
  funext y
  rw [← lintegral_indicator measurableSet_ball]
  rfl

/-- Actual usual centered averages, with rational positive radii. -/
def actualRationalCenteredMaximal (d : ℕ) (F : CriticalSpatial d → ℝ≥0∞)
    (y : CriticalSpatial d) : ℝ≥0∞ :=
  ⨆ (q : ℚ) (_ : 0<(q:ℝ)),
    (∫⁻ z in Metric.ball y (q:ℝ), F z ∂volume) / criticalBallVolume d (q:ℝ)

theorem actual_centered_maximal_measurable (d : ℕ) (F : CriticalSpatial d → ℝ≥0∞)
    (hF : Measurable F) : Measurable (actualRationalCenteredMaximal d F) := by
  unfold actualRationalCenteredMaximal
  exact Measurable.iSup (fun q => Measurable.iSup (fun _ =>
    (critical_measurable_centered_ball_lintegral d volume F hF (q:ℝ)).div measurable_const))

def actualMeasureRationalCutoff (d : ℕ) (μ : Measure (CriticalSpatial d))
    (ε : ℝ) (x : CriticalSpatial d) : ℝ≥0∞ :=
  ⨆ (q : ℚ) (_ : ε<(q:ℝ)), μ (Metric.ball x (q:ℝ))/ENNReal.ofReal ((q:ℝ)^d)

theorem actual_measure_rational_cutoff_measurable (d : ℕ) (μ : Measure (CriticalSpatial d))
    [SFinite μ] (ε : ℝ) : Measurable (actualMeasureRationalCutoff d μ ε) := by
  unfold actualMeasureRationalCutoff
  refine Measurable.iSup (fun q => Measurable.iSup (fun _ => ?_))
  have h := critical_measurable_centered_ball_lintegral d μ (fun _ => 1) measurable_const (q:ℝ)
  have hball : Measurable (fun y : CriticalSpatial d => μ (Metric.ball y (q:ℝ))) := by
    simpa only [setLIntegral_const,one_mul] using h
  exact hball.div measurable_const

theorem actual_ball_mass_le_smoothed_bigger_ball (d : ℕ)
    (μ : Measure (CriticalSpatial d)) [SFinite μ] {ε r R : ℝ} (hε : 0<ε)
    (x y : CriticalSpatial d) (hy : dist x y < ε) (hR : r+2*ε < R) :
    μ (Metric.ball x r) ≤ ∫⁻ z in Metric.ball y R, actualBallSmoothedDensity d μ ε z ∂volume := by
  let U := Metric.ball y R
  let F : CriticalSpatial d → ℝ≥0∞ := U.indicator 1
  have hF : Measurable F := measurable_const.indicator measurableSet_ball
  have hpair := actual_ball_smoothed_weighted d μ ε F hF
  have hleft : (fun z => F z*actualBallSmoothedDensity d μ ε z) =
      U.indicator (actualBallSmoothedDensity d μ ε) := by
    funext z
    by_cases hz : z∈U <;> simp [F,hz]
  rw [hleft,lintegral_indicator measurableSet_ball] at hpair
  rw [hpair,← lintegral_indicator_one (μ := μ) (measurableSet_ball (x := x) (ε := r))]
  refine lintegral_mono (fun w => ?_)
  by_cases hw : w∈Metric.ball x r
  · rw [indicator_of_mem hw,Pi.one_apply,← actual_uniform_ball_kernel_mass d hε w]
    refine le_of_eq (lintegral_congr (fun z => ?_))
    by_cases hz : dist z w < ε
    · have hzU : z∈U := Metric.mem_ball.2 (by
        have htri := dist_triangle4 z w x y
        have hw' : dist w x < r := Metric.mem_ball.1 hw
        linarith)
      simp [F,hzU]
    · simp [actualUniformBallKernel,hz]
  · rw [indicator_of_notMem hw]
    exact bot_le

def actualBallMaximalTransferConstant (d : ℕ) : ℝ≥0∞ :=
  (4:ℝ≥0∞)^d*criticalBallVolume d 1

theorem actual_rational_cutoff_le_smoothed_maximal (d : ℕ)
    (μ : Measure (CriticalSpatial d)) [SFinite μ] {ε : ℝ} (hε : 0<ε)
    (x y : CriticalSpatial d) (hy : dist x y < ε) :
    actualMeasureRationalCutoff d μ ε x ≤ actualBallMaximalTransferConstant d *
      actualRationalCenteredMaximal d (actualBallSmoothedDensity d μ ε) y := by
  let f := actualBallSmoothedDensity d μ ε
  let M := actualRationalCenteredMaximal d f y
  let K := actualBallMaximalTransferConstant d
  unfold actualMeasureRationalCutoff
  refine iSup_le (fun q => iSup_le (fun hq => ?_))
  have hq₀ : (0:ℝ)<q := hε.trans hq
  obtain ⟨s,hs,h4⟩ := exists_rat_btwn (by linarith : (q:ℝ)+2*ε < 4*(q:ℝ))
  have hs₀ : (0:ℝ)<s := (by linarith : 0<(q:ℝ)+2*ε).trans hs
  have hv : (∫⁻ z in Metric.ball y (s:ℝ), f z ∂volume) ≤ criticalBallVolume d (s:ℝ)*M := by
    apply (ENNReal.div_le_iff' (critical_ball_volume_pos d hs₀).ne'
      (critical_ball_volume_ne_top d _)).1
    exact le_iSup_of_le s (le_iSup_of_le hs₀ le_rfl)
  have hpow : ENNReal.ofReal ((s:ℝ)^d) ≤ (4:ℝ≥0∞)^d * ENNReal.ofReal ((q:ℝ)^d) := by
    have hp := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hs₀.le h4.le d)
    have h4p : ENNReal.ofReal ((4:ℝ)^d) = (4:ℝ≥0∞)^d := by
      rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤4)]
      norm_num
    rwa [mul_pow,ENNReal.ofReal_mul (by positivity : 0≤(4:ℝ)^d),h4p] at hp
  have hvs : criticalBallVolume d (s:ℝ) ≤
      ENNReal.ofReal ((q:ℝ)^d)*K := by
    rw [← critical_ball_volume_at_center d (0 : CriticalSpatial d) (s:ℝ),
      critical_ball_volume_scale d (0 : CriticalSpatial d) hs₀]
    exact (mul_le_mul_right' hpow _).trans (le_of_eq (by dsimp only [K,actualBallMaximalTransferConstant]; ac_rfl))
  apply (ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr (pow_pos hq₀ _)).ne'
    ENNReal.ofReal_ne_top).2
  exact (actual_ball_mass_le_smoothed_bigger_ball d μ hε x y hy hs).trans
    (hv.trans ((mul_le_mul_right' hvs M).trans (le_of_eq (mul_assoc _ _ _))))

theorem actual_rational_cutoff_weighted_moment_le (d : ℕ)
    (μ : Measure (CriticalSpatial d)) [SFinite μ] {ε : ℝ} (hε : 0<ε) (m : ℕ) :
    (∫⁻ x, (actualMeasureRationalCutoff d μ ε x)^m ∂μ) ≤
      (actualBallMaximalTransferConstant d)^m *
        ∫⁻ z, (actualRationalCenteredMaximal d (actualBallSmoothedDensity d μ ε) z)^m *
          actualBallSmoothedDensity d μ ε z ∂volume := by
  let A := actualMeasureRationalCutoff d μ ε
  let f := actualBallSmoothedDensity d μ ε
  let M := actualRationalCenteredMaximal d f
  let K := actualBallMaximalTransferConstant d
  let k := actualUniformBallKernel d ε
  have hk := actual_uniform_ball_kernel_measurable d ε
  have hM : Measurable M := actual_centered_maximal_measurable d f
    (actual_ball_smoothed_measurable d μ ε)
  have hz (x : CriticalSpatial d) : Measurable (fun z => k (z,x)) :=
    hk.comp (measurable_id.prodMk measurable_const)
  have hg : Measurable (fun x => ∫⁻ z, (M z)^m*k (z,x) ∂volume) :=
    (((hM.comp measurable_snd).pow_const m).mul
      (hk.comp measurable_swap)).lintegral_prod_right'
  calc
    _ = ∫⁻ x, ∫⁻ z, (A x)^m*k (z,x) ∂volume ∂μ := by
      refine lintegral_congr (fun x => ?_)
      rw [lintegral_const_mul _ (hz x)]
      change (A x)^m = (A x)^m * ∫⁻ z, actualUniformBallKernel d ε (z,x) ∂volume
      rw [actual_uniform_ball_kernel_mass d hε,mul_one]
    _ ≤ ∫⁻ x, ∫⁻ z, K^m*((M z)^m*k (z,x)) ∂volume ∂μ := by
      refine lintegral_mono (fun x => lintegral_mono (fun z => ?_))
      by_cases h : dist x z < ε
      · have hp := pow_le_pow_left' (actual_rational_cutoff_le_smoothed_maximal d μ hε x z h) m
        rw [mul_pow] at hp
        exact (mul_le_mul_right' hp (k (z,x))).trans (le_of_eq (mul_assoc _ _ _))
      · have h' : ¬dist z x < ε := by rwa [dist_comm z x]
        simp [k,actualUniformBallKernel,h']
    _ = ∫⁻ x, K^m*(∫⁻ z, (M z)^m*k (z,x) ∂volume) ∂μ := by
      refine lintegral_congr (fun x => ?_)
      exact lintegral_const_mul _ ((hM.pow_const m).mul (hz x))
    _ = K^m * ∫⁻ x, ∫⁻ z, (M z)^m*k (z,x) ∂volume ∂μ :=
      lintegral_const_mul _ hg
    _ = _ := congrArg (K^m * ·) (actual_ball_smoothed_weighted d μ ε
      (fun z => (M z)^m) (hM.pow_const m)).symm

end
end CriticalRange
