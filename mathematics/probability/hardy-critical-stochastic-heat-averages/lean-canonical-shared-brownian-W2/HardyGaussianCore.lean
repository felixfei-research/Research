import HardyFirstTaylor
open Set MeasureTheory
namespace HardyShortTime

/-- Cancellation on the centered ball uses invariance under the actual
negation map, not an assertion about the integral of the Taylor term. -/
theorem centered_core_linear_zero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (hneg : MeasurePreserving (fun w : E => -w) μ μ)
    (d : E → ℝ) (hd : ∀ w, d (-w) = -d w) {r : ℝ}
    :
    (∫ w in {w : E | ‖w‖ ≤ r}, d w ∂μ) = 0 := by
  have hs : MeasurableSet {w : E | ‖w‖ ≤ r} := by
    exact isClosed_le continuous_norm continuous_const |>.measurableSet
  rw [← integral_indicator hs]
  let g := {w : E | ‖w‖ ≤ r}.indicator d
  have he : (fun w : E => g (-w)) = fun w => -g w := by
    funext w
    by_cases h : ‖w‖ ≤ r <;> simp [g, h, hd]
  have h := hneg.integral_comp (MeasurableEquiv.neg E).measurableEmbedding g
  change (∫ w, g (-w) ∂μ) = ∫ w, g w ∂μ at h
  rw [he, integral_neg] at h
  change (∫ w, g w ∂μ) = 0
  linarith
end HardyShortTime
