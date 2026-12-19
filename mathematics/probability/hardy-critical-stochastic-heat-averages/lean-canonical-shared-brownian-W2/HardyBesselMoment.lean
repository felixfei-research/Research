import HardyRadialStop
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Set MeasureTheory
namespace HardyShortTime

theorem add_rpow_le_two_rpow_mul_sum {r y a : ℝ}
    (hr : 0 ≤ r) (hy : 0 ≤ y) (ha : 0 < a) :
    (r+y)^a ≤ 2^a * (r^a+y^a) := by
  have hm : 0 ≤ max r y := le_trans hr (le_max_left _ _)
  have hh : r+y ≤ 2*max r y := by linarith [le_max_left r y,le_max_right r y]
  calc
    _ ≤ (2*max r y)^a := Real.rpow_le_rpow (add_nonneg hr hy) hh ha.le
    _ = 2^a*(max r y)^a := Real.mul_rpow (by norm_num) hm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
      rcases le_total r y with h|h
      · rw [max_eq_right h]; linarith [Real.rpow_nonneg hr a]
      · rw [max_eq_left h]; linarith [Real.rpow_nonneg hy a]

/-- Moment bound for the literal translated two-dimensional Gaussian in the
annular BES(2) ground transform. This is uniform over the time interval
once the centered moment is bounded there. -/
theorem bessel2_ground_moment {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (G : Ω → E) (z : E) {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    (hz : 0 < ‖z‖)
    (hG : Integrable (fun ω => ‖G ω‖^a) μ)
    (hM : Integrable (fun ω => ‖z + G ω‖^a) μ)
    (hGB : (∫ ω, ‖G ω‖^a ∂μ) ≤ B) :
    (‖z‖^a)⁻¹ * (∫ ω, ‖z+G ω‖^a ∂μ) ≤
      2^a * (1 + (‖z‖^a)⁻¹ * B) := by
  have hn : 0 < ‖z‖^a := Real.rpow_pos_of_pos hz _
  have h2 : 0 ≤ (2:ℝ)^a := Real.rpow_nonneg (by norm_num) _
  have hi : Integrable (fun ω => ‖z‖^a + ‖G ω‖^a) μ := (integrable_const _).add hG
  have hdom : (∫ ω, ‖z+G ω‖^a ∂μ) ≤ 2^a * (‖z‖^a+B) := calc
    _ ≤ ∫ ω, 2^a * (‖z‖^a+‖G ω‖^a) ∂μ := by
      refine integral_mono hM (hi.const_mul _) (fun ω => ?_)
      exact (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) ha.le).trans
        (add_rpow_le_two_rpow_mul_sum (norm_nonneg _) (norm_nonneg _) ha)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (integrable_const _) hG]
      simp only [integral_const, measureReal_univ_eq_one, one_smul]
      exact mul_le_mul_of_nonneg_left (add_le_add_left hGB _) h2
  calc
    _ ≤ (‖z‖^a)⁻¹ * (2^a * (‖z‖^a+B)) :=
      mul_le_mul_of_nonneg_left hdom (inv_nonneg.mpr hn.le)
    _ = _ := by field_simp
end HardyShortTime
