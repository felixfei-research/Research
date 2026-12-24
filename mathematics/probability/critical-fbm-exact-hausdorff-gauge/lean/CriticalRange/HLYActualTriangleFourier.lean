import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Actual one-dimensional tent and its Fourier transform with respect to Lebesgue
measure. Mathlib's Fourier variable is in cycles; the last four theorems use
the angular-frequency variable of the Gaussian rectangle.
-/

noncomputable section

open MeasureTheory Set
open scoped Convolution FourierTransform Interval

namespace CriticalRange

/-- The half-width here is w/2, so the convolution has half-width w. -/
def hlyTriangleBoxInterval (w : ℝ) : Set ℝ := Set.Icc (-(w / 2)) (w / 2)

def hlyTriangleBox (w : ℝ) : ℝ → ℂ :=
  (hlyTriangleBoxInterval w).indicator (fun _ => (1 : ℂ))

def hlyTriangleTent (w x : ℝ) : ℝ := max (w - |x|) 0 / w

def hlyTriangleCycleSpectrum (w v : ℝ) : ℝ :=
  w * (Real.sinc (Real.pi * w * v)) ^ 2

def hlyTriangleAngularSpectrum (w u : ℝ) : ℝ :=
  w * (Real.sinc (w * u / 2)) ^ 2

theorem hly_triangle_tent_formula {w : ℝ} (hw : 0 < w) (x : ℝ) :
    hlyTriangleTent w x = max (1 - |x| / w) 0 := by
  have ha : (w - |x|) / w = 1 - |x| / w := by rw [sub_div, div_self hw.ne']
  by_cases hx : 0 ≤ w - |x|
  · rw [hlyTriangleTent, max_eq_left hx, ← ha, max_eq_left (div_nonneg hx hw.le)]
  · have hx' : w - |x| ≤ 0 := le_of_not_ge hx
    rw [hlyTriangleTent, max_eq_right hx', ← ha,
      max_eq_right (div_nonpos_of_nonpos_of_nonneg hx' hw.le), zero_div]

theorem hly_triangle_tent_nonneg {w : ℝ} (hw : 0 < w) (x : ℝ) :
    0 ≤ hlyTriangleTent w x := by
  rw [hly_triangle_tent_formula hw]
  exact le_max_right _ _

theorem hly_triangle_tent_le_one {w : ℝ} (hw : 0 < w) (x : ℝ) :
    hlyTriangleTent w x ≤ 1 := by
  rw [hly_triangle_tent_formula hw]
  exact max_le (sub_le_self _ (div_nonneg (abs_nonneg x) hw.le)) zero_le_one

theorem hly_triangle_tent_eq_zero {w x : ℝ} (hx : w ≤ |x|) :
    hlyTriangleTent w x = 0 := by
  rw [hlyTriangleTent, max_eq_right (sub_nonpos.mpr hx), zero_div]

private theorem hly_triangle_tent_continuous (w : ℝ) : Continuous (hlyTriangleTent w) := by
  unfold hlyTriangleTent
  have hc : Continuous (fun x : ℝ => w - |x|) := continuous_const.sub continuous_abs
  exact (hc.max (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))).div_const w

private theorem hly_triangle_tent_integrable (w : ℝ) : Integrable (hlyTriangleTent w) := by
  have hs : Function.support (hlyTriangleTent w) ⊆ Set.Icc (-w) w := by
    intro x hx
    by_contra hm
    have ha : ¬ |x| ≤ w := fun ha => hm (abs_le.mp ha)
    exact (Function.mem_support.mp hx) (hly_triangle_tent_eq_zero (le_of_lt (lt_of_not_ge ha)))
  have hi : IntegrableOn (hlyTriangleTent w) (Set.Icc (-w) w) :=
    (hly_triangle_tent_continuous w).integrableOn_Icc
  exact (integrableOn_iff_integrable_of_support_subset hs).mp hi

private theorem hly_triangle_box_integrable (w : ℝ) : Integrable (hlyTriangleBox w) := by
  unfold hlyTriangleBox hlyTriangleBoxInterval
  have hi : IntegrableOn (fun _ : ℝ => (1 : ℂ)) (Set.Icc (-(w / 2)) (w / 2)) :=
    continuous_const.integrableOn_Icc
  exact hi.integrable_indicator measurableSet_Icc

private theorem hly_triangle_intersect (w x : ℝ) :
    hlyTriangleBoxInterval w ∩ (fun t : ℝ => x - t) ⁻¹' hlyTriangleBoxInterval w =
    Set.Icc (max (-(w / 2)) (x - w / 2)) (min (w / 2) (x + w / 2)) := by
  ext t
  simp only [hlyTriangleBoxInterval, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc,
    max_le_iff, le_min_iff]
  constructor <;> rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private theorem hly_triangle_intersect_volume (w x : ℝ) :
    (volume : Measure ℝ).real
      (hlyTriangleBoxInterval w ∩ (fun t : ℝ => x - t) ⁻¹' hlyTriangleBoxInterval w) =
    max (w - |x|) 0 := by
  rw [hly_triangle_intersect, Real.volume_real_Icc]
  rcases le_total 0 x with hx | hx
  · rw [min_eq_left (by linarith : w / 2 ≤ x + w / 2),
      max_eq_right (by linarith : -(w / 2) ≤ x - w / 2), abs_of_nonneg hx]
    congr 1
    ring
  · rw [min_eq_right (by linarith : x + w / 2 ≤ w / 2),
      max_eq_left (by linarith : x - w / 2 ≤ -(w / 2)), abs_of_nonpos hx]
    congr 1
    ring

theorem hly_triangle_box_convolution (w x : ℝ) :
    (hlyTriangleBox w ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] hlyTriangleBox w) x =
    ((max (w - |x|) 0 : ℝ) : ℂ) := by
  let S := hlyTriangleBoxInterval w ∩ (fun t : ℝ => x - t) ⁻¹' hlyTriangleBoxInterval w
  have hS : MeasurableSet S := by
    dsimp only [S]
    rw [hly_triangle_intersect]
    exact measurableSet_Icc
  have hf : (fun t : ℝ => hlyTriangleBox w t * hlyTriangleBox w (x - t)) =
      S.indicator (fun _ => (1 : ℂ)) := by
    funext t
    by_cases h₁ : t ∈ hlyTriangleBoxInterval w <;>
      by_cases h₂ : x - t ∈ hlyTriangleBoxInterval w <;>
      simp [hlyTriangleBox, S, h₁, h₂]
  rw [MeasureTheory.convolution_mul, hf, integral_indicator_const _ hS]
  change (((volume : Measure ℝ).real S) • (1 : ℂ)) = _
  rw [show (volume : Measure ℝ).real S = max (w - |x|) 0 from hly_triangle_intersect_volume w x]
  simp only [Complex.real_smul, mul_one]

theorem hly_triangle_tent_normalized_convolution (w x : ℝ) :
    ((hlyTriangleTent w x : ℝ) : ℂ) =
      (w : ℂ)⁻¹ *
        (hlyTriangleBox w ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] hlyTriangleBox w) x := by
  rw [hly_triangle_box_convolution, hlyTriangleTent, Complex.ofReal_div, div_eq_mul_inv]
  exact mul_comm _ _

private def hlyTriangleChar (v x : ℝ) : ℂ :=
  Complex.exp (((-2 * Real.pi * x * v : ℝ) : ℂ) * Complex.I)

private theorem hly_triangle_char_continuous (v : ℝ) : Continuous (hlyTriangleChar v) := by
  unfold hlyTriangleChar
  fun_prop

private theorem hly_triangle_char_norm (v x : ℝ) : ‖hlyTriangleChar v x‖ = 1 := by
  simp [hlyTriangleChar, Complex.norm_exp, Complex.mul_I_re]

private theorem hly_triangle_char_add (v x y : ℝ) :
    hlyTriangleChar v (x + y) = hlyTriangleChar v x * hlyTriangleChar v y := by
  have he : -2 * Real.pi * (x + y) * v =
      (-2 * Real.pi * x * v) + (-2 * Real.pi * y * v) := by ring
  unfold hlyTriangleChar
  rw [he, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Real Lebesgue convolution theorem, using the measure-preserving shear and genuine L¹ Fubini. -/
private theorem hly_triangle_fourier_convolution_mul {f g : ℝ → ℂ}
    (hf : Integrable f) (hg : Integrable g) (v : ℝ) :
    𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g) v = 𝓕 f v * 𝓕 g v := by
  let μ : Measure ℝ := volume
  let F : ℝ → ℂ := fun t => hlyTriangleChar v t * f t
  let G : ℝ → ℂ := fun t => hlyTriangleChar v t * g t
  have hV : ∃ C, ∀ x, ‖hlyTriangleChar v x‖ ≤ C :=
    ⟨1, fun x => (hly_triangle_char_norm v x).le⟩
  have hF : Integrable F μ :=
    hf.bdd_mul (hly_triangle_char_continuous v).aestronglyMeasurable hV
  have hG : Integrable G μ :=
    hg.bdd_mul (hly_triangle_char_continuous v).aestronglyMeasurable hV
  have hs : MeasurePreserving (fun p : ℝ × ℝ => (p.2, p.1 - p.2)) (μ.prod μ) (μ.prod μ) := by
    have he : (fun p : ℝ × ℝ => (p.2, -p.2 + p.1)) =
        (fun p : ℝ × ℝ => (p.2, p.1 - p.2)) := by
      funext p
      congr 1
      ring
    rw [← he]
    exact measurePreserving_prod_neg_add_swap μ μ
  have hP : Integrable (fun p : ℝ × ℝ => F p.1 * G p.2)
      (Measure.map (fun p : ℝ × ℝ => (p.2, p.1 - p.2)) (μ.prod μ)) := by
    rw [hs.map_eq]
    exact hF.mul_prod hG
  have hI : Integrable (Function.uncurry (fun x t : ℝ => F t * G (x - t))) (μ.prod μ) :=
    hP.comp_measurable hs.measurable
  have hfactor (x t : ℝ) :
      hlyTriangleChar v x * (f t * g (x - t)) = F t * G (x - t) := by
    have he : hlyTriangleChar v x = hlyTriangleChar v t * hlyTriangleChar v (x - t) := by
      rw [← hly_triangle_char_add, show t + (x - t) = x by ring]
    rw [he]
    dsimp only [F, G]
    ring
  simp only [Real.fourierIntegral_real_eq_integral_exp_smul, smul_eq_mul,
    MeasureTheory.convolution_mul]
  change (∫ x, hlyTriangleChar v x * (∫ t, f t * g (x - t) ∂μ) ∂μ) =
    (∫ t, F t ∂μ) * (∫ s, G s ∂μ)
  calc
    _ = ∫ x, (∫ t, hlyTriangleChar v x * (f t * g (x - t)) ∂μ) ∂μ := by
      simp_rw [integral_const_mul]
    _ = ∫ x, (∫ t, F t * G (x - t) ∂μ) ∂μ := by simp_rw [hfactor]
    _ = ∫ t, (∫ x, F t * G (x - t) ∂μ) ∂μ := integral_integral_swap hI
    _ = ∫ t, (∫ s, F t * G s ∂μ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact integral_sub_right_eq_self (fun s : ℝ => F t * G s) t
    _ = _ := by
      calc
        _ = ∫ t, F t * (∫ s, G s ∂μ) ∂μ := by simp_rw [integral_const_mul]
        _ = _ := integral_mul_const (∫ s, G s ∂μ) F

/-- Symmetric box integral with the zero frequency included. -/
private theorem hly_triangle_box_scaled_integral (w k : ℝ) :
    (∫ t in -(w / 2)..(w / 2), Complex.exp (((k * t : ℝ) : ℂ) * Complex.I)) =
      ((w * Real.sinc (k * (w / 2)) : ℝ) : ℂ) := by
  by_cases hk : k = 0
  · rw [hk]
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, Real.sinc_zero, mul_one,
      intervalIntegral.integral_const, Complex.real_smul]
    exact congrArg Complex.ofReal (by ring : w / 2 - -(w / 2) = w)
  · have hneg : k * -(w / 2) = -(k * (w / 2)) := by ring
    have h := intervalIntegral.smul_integral_comp_mul_left
      (a := -(w / 2)) (b := w / 2)
      (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) k
    rw [hneg, _root_.integral_exp_mul_I_eq_sinc] at h
    have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
    apply mul_left_cancel₀ hkC
    calc
      _ = 2 * ((k * (w / 2) : ℝ) : ℂ) *
          (Real.sinc (k * (w / 2)) : ℂ) := by
        simpa only [Complex.real_smul] using h
      _ = _ := by push_cast; ring

theorem hly_triangle_box_fourier {w : ℝ} (hw : 0 < w) (v : ℝ) :
    𝓕 (hlyTriangleBox w) v = ((w * Real.sinc (Real.pi * w * v) : ℝ) : ℂ) := by
  simp only [Real.fourierIntegral_real_eq_integral_exp_smul, smul_eq_mul]
  change (∫ x : ℝ, hlyTriangleChar v x * hlyTriangleBox w x) = _
  have hbox : (fun x => hlyTriangleChar v x * hlyTriangleBox w x) =
      (hlyTriangleBoxInterval w).indicator (hlyTriangleChar v) := by
    funext x
    by_cases hx : x ∈ hlyTriangleBoxInterval w <;> simp [hlyTriangleBox, hx]
  have hIcc : MeasurableSet (hlyTriangleBoxInterval w) := measurableSet_Icc
  have hab : -(w / 2) ≤ w / 2 := by linarith
  rw [hbox, integral_indicator hIcc, hlyTriangleBoxInterval, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  let k : ℝ := -2 * Real.pi * v
  calc
    _ = ∫ x in -(w / 2)..(w / 2), Complex.exp (((k * x : ℝ) : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun x _ => ?_
      unfold hlyTriangleChar
      rw [show -2 * Real.pi * x * v = k * x by dsimp only [k]; ring]
    _ = ((w * Real.sinc (k * (w / 2)) : ℝ) : ℂ) := hly_triangle_box_scaled_integral w k
    _ = _ := by
      rw [show k * (w / 2) = -(Real.pi * w * v) by dsimp only [k]; ring, Real.sinc_neg]

private theorem hly_triangle_fourier_const_mul (c : ℂ) (f : ℝ → ℂ) (v : ℝ) :
    𝓕 (fun x => c * f x) v = c * 𝓕 f v := by
  simp only [Real.fourierIntegral_real_eq_integral_exp_smul, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

theorem hly_triangle_tent_fourier {w : ℝ} (hw : 0 < w) (v : ℝ) :
    𝓕 (fun x : ℝ => (hlyTriangleTent w x : ℂ)) v = (hlyTriangleCycleSpectrum w v : ℂ) := by
  let g : ℝ → ℂ := hlyTriangleBox w ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] hlyTriangleBox w
  have hfg : (fun x : ℝ => (hlyTriangleTent w x : ℂ)) = fun x => (w : ℂ)⁻¹ * g x :=
    funext (hly_triangle_tent_normalized_convolution w)
  have hg : 𝓕 g v =
      (((w * Real.sinc (Real.pi * w * v) : ℝ) : ℂ) *
        ((w * Real.sinc (Real.pi * w * v) : ℝ) : ℂ)) := by
    dsimp only [g]
    rw [hly_triangle_fourier_convolution_mul (hly_triangle_box_integrable w)
      (hly_triangle_box_integrable w), hly_triangle_box_fourier hw]
  have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  rw [hfg, hly_triangle_fourier_const_mul, hg, hlyTriangleCycleSpectrum]
  push_cast
  calc
    _ = ((w : ℂ)⁻¹ * (w : ℂ)) *
        ((w : ℂ) * (Real.sinc (Real.pi * w * v) : ℂ) ^ 2) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hwC, one_mul]

private theorem hly_triangle_sinc_mul (x : ℝ) : Real.sinc x * x = Real.sin x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.sinc_of_ne_zero hx, div_mul_cancel₀ _ hx]

/-- The L¹ tail is bounded by a multiple of (1 + v²)⁻¹, including at v = 0. -/
private theorem hly_triangle_scaled_sinc_sq_integrable {c : ℝ} (hc : c ≠ 0) :
    Integrable (fun v : ℝ => (Real.sinc (c * v)) ^ 2) := by
  have hbase : Integrable (fun v : ℝ => (1 + v ^ 2)⁻¹) := integrable_inv_one_add_sq
  have hcont : Continuous (fun v : ℝ => (Real.sinc (c * v)) ^ 2) :=
    (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
  refine (hbase.const_mul (1 + (c ^ 2)⁻¹)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [] with v
  have h₁ : (Real.sinc (c * v)) ^ 2 ≤ 1 := by
    simpa only [sq_abs, one_pow] using
      (pow_le_pow_left₀ (abs_nonneg (Real.sinc (c * v))) (Real.abs_sinc_le_one (c * v)) 2)
  have h₂ : (Real.sinc (c * v)) ^ 2 * v ^ 2 ≤ (c ^ 2)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ (sq_pos_of_ne_zero hc)).2
    calc
      _ = (Real.sinc (c * v) * (c * v)) ^ 2 := by ring
      _ ≤ 1 := by rw [hly_triangle_sinc_mul]; exact Real.sin_sq_le_one _
  rw [Real.norm_of_nonneg (sq_nonneg _), ← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < (1 : ℝ) + v ^ 2)).2
  rw [mul_add, mul_one]
  exact add_le_add h₁ h₂

theorem hly_triangle_cycle_spectrum_integrable {w : ℝ} (hw : 0 < w) :
    Integrable (hlyTriangleCycleSpectrum w) := by
  change Integrable (fun v : ℝ => w * (Real.sinc (Real.pi * w * v)) ^ 2)
  exact (hly_triangle_scaled_sinc_sq_integrable (mul_ne_zero Real.pi_ne_zero hw.ne')).const_mul w

theorem hly_triangle_angular_spectrum_integrable {w : ℝ} (hw : 0 < w) :
    Integrable (hlyTriangleAngularSpectrum w) := by
  have h : Integrable (fun u : ℝ => w * (Real.sinc ((w / 2) * u)) ^ 2) :=
    (hly_triangle_scaled_sinc_sq_integrable (ne_of_gt (by positivity : 0 < w / 2))).const_mul w
  have hs (u : ℝ) : (w / 2) * u = w * u / 2 := by ring
  simp_rw [hs] at h
  exact h

theorem hly_triangle_angular_spectrum_nonneg {w : ℝ} (hw : 0 < w) (u : ℝ) :
    0 ≤ hlyTriangleAngularSpectrum w u := mul_nonneg hw.le (sq_nonneg _)

private theorem hly_triangle_sinc_ge_half {y : ℝ} (hy : |y| ≤ 1 / 2) :
    1 / 2 ≤ Real.sinc y := by
  have hsym : Real.sinc |y| = Real.sinc y := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sinc_neg]
  rw [← hsym]
  by_cases h0 : |y| = 0
  · rw [h0, Real.sinc_zero]
    norm_num
  have hpos : 0 < |y| := lt_of_le_of_ne (abs_nonneg y) (fun h => h0 h.symm)
  have hle : |y| ≤ 1 := by linarith
  have hsin := (Real.sin_gt_sub_cube hpos hle).le
  have hsquare : |y| ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg y) hle 2
  have hcube : |y| ^ 3 ≤ |y| := calc
    _ = |y| * |y| ^ 2 := by ring
    _ ≤ |y| := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsquare (abs_nonneg y)
  rw [Real.sinc_of_ne_zero h0, le_div_iff₀ hpos]
  linarith

/-- This is the coefficient used on each true Gaussian rectangle axis. -/
theorem hly_triangle_angular_spectrum_lower {w σ u : ℝ}
    (hw : 0 < w) (hσ : 0 < σ) (hwσ : w ≤ σ) (hu : |u| ≤ σ⁻¹) :
    w / 4 ≤ hlyTriangleAngularSpectrum w u := by
  have ha : |w * u / 2| ≤ 1 / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hw, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).2
    calc
      w * |u| ≤ w * σ⁻¹ := mul_le_mul_of_nonneg_left hu hw.le
      _ ≤ σ * σ⁻¹ := mul_le_mul_of_nonneg_right hwσ (inv_nonneg.mpr hσ.le)
      _ = 1 := mul_inv_cancel₀ hσ.ne'
  have hb := pow_le_pow_left₀ (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (hly_triangle_sinc_ge_half ha) 2
  unfold hlyTriangleAngularSpectrum
  calc
    w / 4 = w * (1 / 2 : ℝ) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hw.le

theorem hly_triangle_spectra_rescale (w v : ℝ) :
    hlyTriangleAngularSpectrum w (2 * Real.pi * v) = hlyTriangleCycleSpectrum w v := by
  rw [hlyTriangleAngularSpectrum, hlyTriangleCycleSpectrum,
    show w * (2 * Real.pi * v) / 2 = Real.pi * w * v by ring]

theorem hly_triangle_tent_inverse_cycles {w : ℝ} (hw : 0 < w) (x : ℝ) :
    (∫ v : ℝ, Complex.exp (((2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I) *
      (hlyTriangleCycleSpectrum w v : ℂ)) = (hlyTriangleTent w x : ℂ) := by
  let f : ℝ → ℂ := fun x => (hlyTriangleTent w x : ℂ)
  let s : ℝ → ℂ := fun v => (hlyTriangleCycleSpectrum w v : ℂ)
  have hs : 𝓕 f = s := funext (hly_triangle_tent_fourier hw)
  have hf : Integrable f := (hly_triangle_tent_integrable w).ofReal
  have hsf : Integrable (𝓕 f) := by
    rw [hs]
    exact (hly_triangle_cycle_spectrum_integrable hw).ofReal
  have hc : Continuous f := Complex.continuous_ofReal.comp (hly_triangle_tent_continuous w)
  have hinv := congrFun (hc.fourier_inversion hf hsf) x
  rw [hs, Real.fourierIntegralInv_eq_fourierIntegral_neg,
    Real.fourierIntegral_real_eq_integral_exp_smul] at hinv
  calc
    _ = ∫ v : ℝ, Complex.exp (((-2 * Real.pi * v * (-x) : ℝ) : ℂ) * Complex.I) • s v := by
      apply integral_congr_ae
      filter_upwards [] with v
      rw [smul_eq_mul, show -2 * Real.pi * v * (-x) = 2 * Real.pi * v * x by ring]
    _ = _ := hinv

private theorem hly_triangle_integral_scale_pos {c : ℝ} (hc : 0 < c) (F : ℝ → ℂ) :
    (∫ v : ℝ, F (c * v)) = c⁻¹ • (∫ u : ℝ, F u) := by
  have h : MeasurableEmbedding (fun v : ℝ => c * v) :=
    (Homeomorph.mulLeft₀ c hc.ne').toMeasurableEquiv.measurableEmbedding
  rw [← h.integral_map F, Real.map_volume_mul_left hc.ne', integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (inv_nonneg.mpr hc.le)]

/-- Exact reconstruction in the angular variable used by the Gaussian exponential. -/
theorem hly_triangle_tent_inverse_angular {w : ℝ} (hw : 0 < w) (x : ℝ) :
    (2 * Real.pi)⁻¹ •
      (∫ u : ℝ, Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) *
        (hlyTriangleAngularSpectrum w u : ℂ)) = (hlyTriangleTent w x : ℂ) := by
  let F : ℝ → ℂ := fun u => Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) *
    (hlyTriangleAngularSpectrum w u : ℂ)
  change (2 * Real.pi)⁻¹ • (∫ u : ℝ, F u) = _
  rw [← hly_triangle_integral_scale_pos (by positivity : 0 < 2 * Real.pi) F]
  have he (v : ℝ) : F (2 * Real.pi * v) =
      Complex.exp (((2 * Real.pi * v * x : ℝ) : ℂ) * Complex.I) *
        (hlyTriangleCycleSpectrum w v : ℂ) := by
    dsimp only [F]
    rw [hly_triangle_spectra_rescale]
  simp_rw [he]
  exact hly_triangle_tent_inverse_cycles hw x

/-- Evaluating the tent at the physical origin normalizes the angular spectrum to mass 2π. -/
theorem hly_triangle_angular_spectrum_mass {w : ℝ} (hw : 0 < w) :
    (∫ u : ℝ, hlyTriangleAngularSpectrum w u) = 2 * Real.pi := by
  have hT : hlyTriangleTent w 0 = 1 := by
    rw [hly_triangle_tent_formula hw]
    norm_num
  have h := hly_triangle_tent_inverse_angular hw 0
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    integral_complex_ofReal, Complex.real_smul, hT, Complex.ofReal_one] at h
  have hreal : (2 * Real.pi)⁻¹ * (∫ u : ℝ, hlyTriangleAngularSpectrum w u) = 1 :=
    Complex.ofReal_injective (by simpa only [Complex.ofReal_mul, Complex.ofReal_one] using h)
  have hp : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  calc
    _ = (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
        (∫ u : ℝ, hlyTriangleAngularSpectrum w u)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hp, one_mul]
    _ = _ := by rw [hreal, mul_one]

def hlyTriangleAngularDensity (w u : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * hlyTriangleAngularSpectrum w u

theorem hly_triangle_angular_density_integral {w : ℝ} (hw : 0 < w) :
    Integrable (hlyTriangleAngularDensity w) ∧
    (∫ u : ℝ, hlyTriangleAngularDensity w u) = 1 := by
  constructor
  · exact (hly_triangle_angular_spectrum_integrable hw).const_mul _
  · simp only [hlyTriangleAngularDensity, integral_const_mul, hly_triangle_angular_spectrum_mass hw,
      inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]

theorem hly_triangle_angular_density_nonneg {w : ℝ} (hw : 0 < w) (u : ℝ) :
    0 ≤ hlyTriangleAngularDensity w u :=
  mul_nonneg (by positivity) (hly_triangle_angular_spectrum_nonneg hw u)

theorem hly_triangle_angular_density_lower {w σ u : ℝ}
    (hw : 0 < w) (hσ : 0 < σ) (hwσ : w ≤ σ) (hu : |u| ≤ σ⁻¹) :
    w / (8 * Real.pi) ≤ hlyTriangleAngularDensity w u := by
  unfold hlyTriangleAngularDensity
  calc
    w / (8 * Real.pi) = (2 * Real.pi)⁻¹ * (w / 4) := by
      field_simp [Real.pi_ne_zero] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hly_triangle_angular_spectrum_lower hw hσ hwσ hu)
      (by positivity)

theorem hly_triangle_tent_inverse_density {w : ℝ} (hw : 0 < w) (x : ℝ) :
    (∫ u : ℝ, Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) *
      (hlyTriangleAngularDensity w u : ℂ)) = (hlyTriangleTent w x : ℂ) := by
  calc
    _ = ∫ u : ℝ, (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
        (Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) *
          (hlyTriangleAngularSpectrum w u : ℂ)) := by
      apply integral_congr_ae
      filter_upwards [] with u
      rw [hlyTriangleAngularDensity,
        Complex.ofReal_mul ((2 * Real.pi)⁻¹) (hlyTriangleAngularSpectrum w u)]
      exact mul_left_comm _ _ _
    _ = _ := by
      rw [integral_const_mul, ← Complex.real_smul]
      exact hly_triangle_tent_inverse_angular hw x

end CriticalRange
