import HardyDensityCompare
open Set MeasureTheory
namespace HardyShortTime

noncomputable def heatD {E : Type*} [NormedAddCommGroup E] (C N t : ℝ) (w : E) :=
  (C / t^N) * Real.exp (-‖w‖^2/(4*t))

/-- Exact doubling of the heat time in the density comparison. -/
theorem heatD_tail_two {E : Type*} [NormedAddCommGroup E] {C N t : ℝ}
    (hC : 0 ≤ C) (ht : 0 < t) (z w : E) (hw : ‖z‖/2 ≤ ‖w‖) :
    heatD C N t w ≤ 2^N * Real.exp (-‖z‖^2/(32*t)) * heatD C N (2*t) w := by
  have hf := heat_exponent_split (norm_nonneg z) hw ht
  have hc : 0 ≤ C/t^N := div_nonneg hC (Real.rpow_nonneg ht.le _)
  calc
    _ ≤ (C/t^N)*(Real.exp (-‖z‖^2/(32*t))*Real.exp (-‖w‖^2/(8*t))) :=
      mul_le_mul_of_nonneg_left hf hc
    _ = _ := by
      unfold heatD
      rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) ht.le]
      have h : (4:ℝ)*(2*t) = 8*t := by ring
      rw [h]
      have h₂ := (Real.rpow_pos_of_pos (show (0:ℝ)<2 by norm_num) N).ne'
      have h₁ := (Real.rpow_pos_of_pos ht N).ne'
      field_simp

/-- Compare at t and 2t inside the actual weighted Lebesgue integral. -/
theorem density_outside_bound {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (ν : Measure E) {C N t : ℝ}
    (hC : 0 ≤ C) (ht : 0 < t) (z : E) (F : E → ℝ) (hF : ∀ w, 0 ≤ F w)
    (hi : Integrable (fun w => heatD C N t w * F w) ν)
    (hj : Integrable (fun w => heatD C N (2*t) w * F w) ν) :
    (∫ w in {w : E | ‖w‖ ≤ ‖z‖/2}ᶜ, heatD C N t w * F w ∂ν)
      ≤ (2^N * Real.exp (-‖z‖^2/(32*t))) * ∫ w, heatD C N (2*t) w * F w ∂ν := by
  let S : Set E := {w | ‖w‖ ≤ ‖z‖/2}
  let K := (2:ℝ)^N*Real.exp (-‖z‖^2/(32*t))
  have hS : MeasurableSet S := (isClosed_le continuous_norm continuous_const).measurableSet
  have hnon : ∀ w, 0 ≤ heatD C N (2*t) w * F w := fun w =>
    mul_nonneg (by unfold heatD; positivity) (hF w)
  calc
    _ ≤ ∫ w in Sᶜ, K*(heatD C N (2*t) w * F w) ∂ν := by
      apply setIntegral_mono_on hi.integrableOn (hj.const_mul _).integrableOn hS.compl
      intro w hw
      change ¬ ‖w‖ ≤ ‖z‖/2 at hw
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (heatD_tail_two hC ht z w (lt_of_not_ge hw).le) (hF w)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hj (ae_of_all _ hnon))
        (by dsimp [K]; positivity)
end HardyShortTime
