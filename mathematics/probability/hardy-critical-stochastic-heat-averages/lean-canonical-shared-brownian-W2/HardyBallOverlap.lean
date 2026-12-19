import HardyTimeCovariance
import Mathlib.MeasureTheory.Group.Integral
open Set MeasureTheory Metric
namespace HardyShortTime

theorem double_ball_covariance_bound {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (F : E → ℝ) (hF : ∀ z, 0 ≤ F z) {R : ℝ}
    (hFbig : IntegrableOn F (ball 0 (2*R)) μ)
    (hFx : ∀ x, x ∈ ball 0 R → IntegrableOn (fun y => F (x-y)) (ball 0 R) μ)
    (hI : IntegrableOn (fun x => ∫ y in ball 0 R, F (x-y) ∂μ) (ball 0 R) μ)
    (hfin : μ (ball 0 R) ≠ ⊤) :
    (∫ x in ball 0 R, ∫ y in ball 0 R, F (x-y) ∂μ ∂μ) ≤
      μ.real (ball 0 R) * (∫ z in ball 0 (2*R), F z ∂μ) := by
  let B : Set E := ball 0 R
  let D : Set E := ball 0 (2*R)
  have hB : MeasurableSet B := isOpen_ball.measurableSet
  have hD : MeasurableSet D := isOpen_ball.measurableSet
  have hb : ∀ x ∈ B, (∫ y in B,F (x-y) ∂μ) ≤ ∫ z in D,F z ∂μ := by
    intro x hx
    let S : Set E := (fun z : E => x-z) ⁻¹' B
    have hs : MeasurableSet S := hB.preimage ((continuous_const.sub continuous_id).measurable)
    have hsD : S ⊆ D := by
      intro z hz
      have hzr : ‖x-z‖ < R := by
        change dist (x-z) 0 < R at hz
        simpa [dist_zero_right] using hz
      have hx' : ‖x‖ < R := by simpa [B, mem_ball,dist_zero_right] using hx
      change dist z 0 < _
      rw [dist_zero_right]
      have ht := norm_sub_le x (x-z)
      rw [sub_sub_cancel] at ht
      linarith
    have he : (∫ y in B,F (x-y) ∂μ) = ∫ z in S,F z ∂μ := by
      rw [← integral_indicator hB, ← integral_indicator hs]
      rw [← integral_sub_left_eq_self (S.indicator F) μ x]
      apply integral_congr_ae
      filter_upwards [] with y
      have hc : x-y ∈ S ↔ y ∈ B := by
        change x-(x-y) ∈ B ↔ y ∈ B
        rw [sub_sub_cancel]
      simp only [Set.indicator]
      by_cases hy : y ∈ B
      · rw [if_pos hy, if_pos (hc.mpr hy)]
      · rw [if_neg hy, if_neg (fun hyS => hy (hc.mp hyS))]
    rw [he]
    exact setIntegral_mono_set hFbig (ae_of_all _ hF) (ae_of_all _ hsD)
  calc
    _ ≤ ∫ _x in B, (∫ z in D,F z ∂μ) ∂μ := by
      exact setIntegral_mono_on hI (integrableOn_const hfin) hB hb
    _ = _ := by rw [setIntegral_const, smul_eq_mul]
end HardyShortTime
