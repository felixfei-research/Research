import SloshingFourierMoment
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set
namespace SloshingNeumann

set_option maxHeartbeats 600000

noncomputable def spectralWeight (g : ℝ → ℂ) (t : ℝ) : ℝ :=
  ‖transform g t‖^2 / |t|

theorem reflected_integrable_on {f : ℝ → ℝ} {s : Set ℝ} (h : IntegrableOn f s) :
    IntegrableOn (fun x => f (-x)) ((fun x : ℝ => -x) ⁻¹' s) := by
  exact (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg (volume : Measure ℝ))
    (Homeomorph.neg ℝ).measurableEmbedding).2 h

theorem low_frequency (g : ℝ → ℂ) (hm : Measurable (transform g))
    (hg : Integrable g) (h0 : (∫ t, g t) = 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hMoment : Integrable (fun t => |t|^δ * ‖g t‖)) :
    IntegrableOn (spectralWeight g) (Ioo (-1:ℝ) 0 ∪ Ioo 0 1) := by
  let β := 2*δ-1
  let C := 2 * ∫ t, |t|^δ * ‖g t‖
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by norm_num) (integral_nonneg fun t => by positivity)
  have hβ : -1 < β := by dsimp [β]; linarith
  have hP : IntegrableOn (fun t : ℝ => t^β) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<1)).2 hβ
  have hP' : IntegrableOn (fun t : ℝ => (-t)^β) (Ioo (-1:ℝ) 0) := by
    have he : (fun x : ℝ => -x) ⁻¹' Ioo (0:ℝ) 1 = Ioo (-1) 0 := by
      apply Set.ext; intro x
      change (0 < -x ∧ -x < 1) ↔ (-1 < x ∧ x < 0)
      constructor <;> rintro ⟨hh,hh'⟩ <;> constructor <;> linarith
    simpa only [he] using reflected_integrable_on hP
  have hb (t : ℝ) (ht : 0 < |t|) : spectralWeight g t ≤ C^2 * |t|^β := by
    unfold spectralWeight
    calc
      _ ≤ (C * |t|^δ)^2 / |t| :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (transform_zero_mean_moment_bound g hg h0 hδ hδ1 hMoment t) 2) ht.le
      _ = _ := by
        rw [mul_pow, ← Real.rpow_mul_natCast ht.le]
        push_cast
        rw [show δ * 2 = β+1 by dsimp [β]; ring, Real.rpow_add ht, Real.rpow_one]
        field_simp
  have hMeas : AEStronglyMeasurable (spectralWeight g) (volume.restrict (Ioo (-1:ℝ) 0)) :=
    (hm.norm.pow_const (2:ℕ) |>.div (by simpa [Real.norm_eq_abs] using
      (continuous_norm.measurable : Measurable fun t : ℝ => ‖t‖))).aestronglyMeasurable
  have hMeas' : Measurable (spectralWeight g) :=
    hm.norm.pow_const (2:ℕ) |>.div (by simpa [Real.norm_eq_abs] using
      (continuous_norm.measurable : Measurable fun t : ℝ => ‖t‖))
  rw [integrableOn_union]
  constructor
  · apply Integrable.mono' (hP'.const_mul (C^2)) hMeas
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 := ht.2
    have ht' : 0 < |t| := abs_pos.mpr ht0.ne
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold spectralWeight; positivity)]
    simpa [abs_of_neg ht0] using hb t ht'
  · apply Integrable.mono' (hP.const_mul (C^2)) hMeas'.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 := ht.1
    have ht' : 0 < |t| := abs_pos.mpr ht0.ne'
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold spectralWeight; positivity)]
    simpa [abs_of_pos ht0] using hb t ht'

theorem high_frequency (g : ℝ → ℂ) (hm : Measurable (transform g))
    {p : ℝ} (hp : 2 < p) (hLp : Integrable fun t => ‖transform g t‖^p) :
    IntegrableOn (spectralWeight g) (Iio (-1:ℝ) ∪ Ioi 1) := by
  let r := 1 - 2/p
  have hp0 : 0 < p := by linarith
  have hr : 0 < r := by
    dsimp [r]
    have h : 2/p < 1 := (div_lt_iff₀ hp0).2 (by linarith)
    linarith
  have hr1 : r < 1 := by
    dsimp [r]
    have h : 0 < 2/p := by positivity
    linarith
  have hinv : (-r⁻¹ : ℝ) < -1 := by
    have hi : 1 < 1/r := (lt_div_iff₀ hr).2 (by linarith)
    rw [one_div] at hi
    linarith
  have ht : IntegrableOn (fun t : ℝ => t^(-r⁻¹)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt hinv (by norm_num : (0:ℝ)<1)
  have ht' : IntegrableOn (fun t : ℝ => (-t)^(-r⁻¹)) (Iio (-1)) := by
    have he : (fun x : ℝ => -x) ⁻¹' Ioi (1:ℝ) = Iio (-1) := by
      apply Set.ext; intro x
      change (1 < -x) ↔ (x < -1)
      constructor <;> intro H <;> linarith
    simpa only [he] using reflected_integrable_on ht
  have hMeas : Measurable (spectralWeight g) :=
    hm.norm.pow_const (2:ℕ) |>.div (by simpa [Real.norm_eq_abs] using
      (continuous_norm.measurable : Measurable fun t : ℝ => ‖t‖))
  have hb (t : ℝ) (h : 0 < |t|) :
      spectralWeight g t ≤ (2/p)*‖transform g t‖^p + r * |t|^(-r⁻¹) := by
    have H := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := 2/p) (w₂ := r) (p₁ := ‖transform g t‖^p) (p₂ := |t|^(-r⁻¹))
      (by positivity) hr.le (by positivity) (by positivity) (by dsimp [r]; ring)
    rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul h.le] at H
    have he : p*(2/p) = 2 := by field_simp
    have he' : -(r⁻¹)*r = -1 := by field_simp
    rw [he, he', Real.rpow_ofNat, Real.rpow_neg_one] at H
    simpa only [spectralWeight, div_eq_mul_inv] using H
  rw [integrableOn_union]
  constructor
  · apply Integrable.mono' (((hLp.integrableOn (s := Iio (-1))).const_mul (2/p)).add (ht'.const_mul r)) hMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Iio] with t ht0
    have hh : t < 0 := by have hh : t < (-1:ℝ) := ht0; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold spectralWeight; positivity)]
    simpa [abs_of_neg hh] using hb t (abs_pos.mpr hh.ne)
  · apply Integrable.mono' (((hLp.integrableOn (s := Ioi 1)).const_mul (2/p)).add (ht.const_mul r)) hMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
    have hh : 0 < t := (zero_lt_one : (0:ℝ)<1).trans ht0
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold spectralWeight; positivity)]
    simpa [abs_of_pos hh] using hb t (abs_pos.mpr hh.ne')

theorem physical_neumann_spectral_energy (g : ℝ → ℂ) (hm : Measurable (transform g))
    (hg : Integrable g) (h0 : (∫ t, g t) = 0)
    {δ p : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hMoment : Integrable fun t => |t|^δ * ‖g t‖)
    (hp : 2 < p) (hLp : Integrable fun t => ‖transform g t‖^p) :
    Integrable (spectralWeight g) := by
  let lo : Set ℝ := Ioo (-1) 0 ∪ Ioo 0 1
  let hi : Set ℝ := Iio (-1) ∪ Ioi 1
  have h : IntegrableOn (spectralWeight g) (lo ∪ hi) :=
    integrableOn_union.mpr ⟨low_frequency g hm hg h0 hδ hδ1 hMoment, high_frequency g hm hp hLp⟩
  let S : Set ℝ := lo ∪ hi
  have hfull : S =ᵐ[volume] (univ : Set ℝ) := by
    change ∀ᵐ x : ℝ ∂volume, S x = (univ : Set ℝ) x

    rw [ae_iff]
    have hs : {x : ℝ | ¬ (S x = univ x)} ⊆ ({-1,0,1} : Set ℝ) := by
      intro x hx
      by_contra H
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at H
      apply hx
      apply propext
      change x ∈ S ↔ True
      rw [iff_true]

      change (x ∈ Ioo (-1:ℝ) 0 ∨ x ∈ Ioo 0 1) ∨ (x ∈ Iio (-1) ∨ x ∈ Ioi 1)
      rcases lt_or_gt_of_ne H.1 with H₁|H₁
      · exact Or.inr (Or.inl H₁)
      · rcases lt_or_gt_of_ne H.2.1 with H₂|H₂
        · exact Or.inl (Or.inl ⟨H₁,H₂⟩)
        · rcases lt_or_gt_of_ne H.2.2 with H₃|H₃
          · exact Or.inl (Or.inr ⟨H₂,H₃⟩)
          · exact Or.inr (Or.inr H₃)
    exact measure_mono_null hs (Set.Finite.measure_zero (by simp : ({-1,0,1} : Set ℝ).Finite) volume)
  have hvol : volume.restrict S = volume := by
    rw [Measure.restrict_congr_set hfull, Measure.restrict_univ]
  exact hvol ▸ h

end SloshingNeumann
