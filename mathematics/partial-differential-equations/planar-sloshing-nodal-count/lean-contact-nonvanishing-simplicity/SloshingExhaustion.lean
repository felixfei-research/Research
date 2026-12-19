import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Topology
namespace SloshingContact

theorem left_edge_tail_sequence (F : ℝ → ℝ) (hnon : ∀ t < 0, 0 ≤ F t) (hF : IntegrableOn F (Iio 0)) :
    ∃ A : ℕ → ℝ, (∀ n, A n < -(n : ℝ)) ∧
    (∀ n, |F (A n)| < ((n : ℝ)+1)⁻¹) := by
  have h (n : ℕ) : ∃ a : ℝ, a < -(n:ℝ) ∧ |F a| < ((n:ℝ)+1)⁻¹ := by
    by_contra H
    push_neg at H
    have hp : 0 < ((n:ℝ)+1)⁻¹ := by positivity
    have hsub : Iio (-(n:ℝ)) ⊆ Iio 0 := Iio_subset_Iio (by exact neg_nonpos.mpr (Nat.cast_nonneg n))
    have hi : Integrable (fun _ : ℝ => ((n:ℝ)+1)⁻¹) (volume.restrict (Iio (-(n:ℝ)))) := by
      apply Integrable.mono' (hF.mono_set hsub) aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      have hh : x < -(n:ℝ) := hx
      rw [Real.norm_eq_abs, abs_of_pos hp]
      simpa [abs_of_nonneg (hnon x (hh.trans_le (neg_nonpos.mpr (Nat.cast_nonneg n))))] using H x hh
    have hfinite := (integrable_const_iff_isFiniteMeasure hp.ne').1 hi
    have hvol := hfinite.measure_univ_lt_top
    simpa [Measure.restrict_apply MeasurableSet.univ, Real.volume_Iio] using hvol
  choose A hA hFA using h
  exact ⟨A,hA,hFA⟩

theorem exhaust_cross_integral (J : ℝ → ℝ) (hJ : Integrable J)
    (hSupport : ∀ t ≥ 0, J t = 0)
    (A B : ℕ → ℝ) (hA : Tendsto A atTop atBot)
    (hB : Tendsto B atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Ioc (A n) (B n), J t) atTop (𝓝 (∫ t, J t)) := by
  simp_rw [← integral_indicator measurableSet_Ioc]
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun t => ‖J t‖)
  · exact Eventually.of_forall fun _ => hJ.aestronglyMeasurable.indicator measurableSet_Ioc
  · exact Eventually.of_forall fun n => Eventually.of_forall fun t => by
      by_cases ht : t ∈ Ioc (A n) (B n)
      · simp [indicator_of_mem ht]
      · simp [indicator_of_notMem ht]
  · exact hJ.norm
  · apply Eventually.of_forall
    intro t
    by_cases ht : t < 0
    · apply tendsto_const_nhds.congr'
      have h₁ : ∀ᶠ n in atTop, A n < t := hA.eventually (eventually_lt_atBot t)
      have h₂ : ∀ᶠ n in atTop, t < B n := hB.eventually (Ioi_mem_nhds ht)
      filter_upwards [h₁,h₂] with n hh₁ hh₂
      simp [indicator_of_mem (show t ∈ Ioc (A n) (B n) from ⟨hh₁,hh₂.le⟩)]
    · have hz := hSupport t (le_of_not_gt ht)
      rw [hz]
      apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)).congr
      intro n
      by_cases h : t ∈ Ioc (A n) (B n) <;> simp [h,hz]

end SloshingContact

namespace SloshingContact

theorem weighted_contact_elimination
    (w dw a J : ℝ → ℝ) (lam : ℝ) (hlam : 0 < lam)
    (hw0 : ∀ t < 0, 0 ≤ w t) (hw : ∀ t < 0, 0 < dw t)
    (hdw : ContinuousOn dw (Iio 0)) (ha : Continuous a)
    (hMass : IntegrableOn (fun t => w t * a t ^ 2) (Iio 0))
    (hNear : Tendsto (fun t => w t * a t ^ 2) (𝓝[<] (0:ℝ)) (𝓝 0))
    (hJ : Integrable J) (hJs : ∀ t ≥ 0, J t = 0) (hPair : (∫ t, J t) = 0)
    -- Literal compact-interval FTC identity for AC trace and the differentiable height weight.
    (hFTC : ∀ l r : ℝ, l < r → r < 0 →
      (∫ t in Ioc l r, dw t * a t^2) =
        w r * a r^2 - w l * a l^2 - (2/lam) * ∫ t in Ioc l r, J t) :
    ∀ t < 0, a t = 0 := by
  let F := fun t => w t * a t ^ 2
  obtain ⟨A,hA,hFA⟩ := left_edge_tail_sequence F (fun t ht => mul_nonneg (hw0 t ht) (sq_nonneg _)) hMass
  let B := fun n : ℕ => -((n:ℝ)+1)⁻¹
  have hBn (n : ℕ) : B n < 0 := by dsimp [B]; exact neg_neg_of_pos (inv_pos.mpr (by positivity))
  have hInv : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hB : Tendsto B atTop (𝓝 0) := by simpa [B] using hInv.neg
  have hB' : Tendsto B atTop (𝓝[<] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨hB, Eventually.of_forall hBn⟩
  have hA' : Tendsto A atTop atBot :=
    tendsto_atBot_mono (fun n => (hA n).le) (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  have hFA' : Tendsto (F ∘ A) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) hInv
    exact le_of_lt (by simpa [Real.norm_eq_abs, Function.comp_def] using hFA n)
  have hFB : Tendsto (F ∘ B) atTop (𝓝 0) := hNear.comp hB'
  have hJ' := exhaust_cross_integral J hJ hJs A B hA' hB
  rw [hPair] at hJ'
  have hrhs : Tendsto
      (fun n => F (B n) - F (A n) - (2/lam) * ∫ t in Ioc (A n) (B n), J t)
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hFB.sub hFA').sub (tendsto_const_nhds.mul hJ')
  have he : Tendsto (fun n => ∫ t in Ioc (A n) (B n), dw t * a t^2) atTop (𝓝 0) := by
    apply hrhs.congr'
    filter_upwards [hA'.eventually (eventually_lt_atBot (-1:ℝ)),
      hB.eventually (Ioi_mem_nhds (by norm_num : (-1:ℝ)<0))] with n hn hn'
    exact (hFTC _ _ (hn.trans hn') (hBn n)).symm
  intro t ht
  by_contra hzero
  let G := fun x => dw x * a x^2
  have hcont : ContinuousOn G (Iio 0) := hdw.mul (ha.continuousOn.pow 2)
  have hGp : 0 < G t := mul_pos (hw t ht) (sq_pos_of_ne_zero hzero)
  have hsmall : ∀ᶠ x in 𝓝 t, G t/2 < G x := by
    have hh : ContinuousAt G t := (hcont t ht).continuousAt (Iio_mem_nhds ht)
    exact hh (Ioi_mem_nhds (by linarith))
  obtain ⟨δ,hδ,hsub⟩ := Metric.eventually_nhds_iff.1 hsmall
  let ϵ := min (δ/2) (-t/2)
  have hϵ : 0 < ϵ := lt_min (by positivity) (by linarith)
  let l := t-ϵ
  let r := t+ϵ
  have hlr : l < r := by dsimp [l,r]; linarith
  have hr0 : r < 0 := by have hh := min_le_right (δ/2) (-t/2); dsimp [r,ϵ]; linarith
  have hsubG : ∀ x ∈ Ioc l r, G t/2 ≤ G x := by
    intro x hx
    have hδ' : ϵ ≤ δ/2 := min_le_left _ _
    have hlx : t-ϵ < x := hx.1
    have hxr : x ≤ t+ϵ := hx.2
    apply le_of_lt
    apply hsub
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hInt (u v : ℝ) (huv : u ≤ v) (hv : v < 0) :
      IntegrableOn G (Ioc u v) := by
    have hS : uIcc u v ⊆ Iio (0:ℝ) := by
      rw [uIcc_of_le huv]
      exact fun x hx => hx.2.trans_lt hv
    exact ((hcont.mono hS).intervalIntegrable).1
  have hp : 0 < (∫ x in Ioc l r, G x) := by
    have hh := setIntegral_ge_of_const_le measurableSet_Ioc
      (by simp : volume (Ioc l r) ≠ ⊤) hsubG (hInt l r hlr.le hr0)
    apply lt_of_lt_of_le _ hh
    simp only [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr.le)]
    exact mul_pos (by linarith) (sub_pos.mpr hlr)
  have hle : ∀ᶠ n in atTop, (∫ x in Ioc l r, G x) ≤ ∫ x in Ioc (A n) (B n), G x := by
    filter_upwards [hA'.eventually (eventually_lt_atBot l), hB.eventually (Ioi_mem_nhds hr0)]
      with n hn hn'
    apply setIntegral_mono_set (hInt _ _ (hn.trans (hlr.trans hn')).le (hBn n))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hx0 := hx.2.trans_lt (hBn n)
      dsimp [G]
      exact mul_nonneg (hw x hx0).le (sq_nonneg _)
    · exact Eventually.of_forall fun x hx => ⟨hn.trans hx.1, hx.2.trans hn'.le⟩
  exact (not_lt_of_ge (le_of_tendsto_of_tendsto tendsto_const_nhds he hle)) hp

end SloshingContact
