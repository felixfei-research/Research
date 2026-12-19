import HardyFirstJoin
open Set MeasureTheory
namespace HardyShortTime

theorem heat_density_tail_integrated {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) (z : E)
    {t N C : ℝ} (ht : 0 < t) (hC : 0 ≤ C)
    (F : E → ℝ) (hF : ∀ w, 0 ≤ F w)
    (ρ₀ : E → ℝ)
    (hρ₀ : ∀ w, ρ₀ w = (C/t^N)*Real.exp (-‖w‖^2/(4*t)))
    (h0 : Integrable (fun w => ρ₀ w * F w) ν)
    (h1 : Integrable (fun w => Real.exp (-‖w‖^2/(8*t)) * F w) ν) :
    (∫ w in {w : E | ‖w‖ ≤ ‖z‖/2}ᶜ, ρ₀ w*F w ∂ν) ≤
      ((C/t^N)*Real.exp (-‖z‖^2/(32*t)))*
        ∫ w, Real.exp (-‖w‖^2/(8*t))*F w ∂ν := by
  let S : Set E := {w | ‖w‖ ≤ ‖z‖/2}
  have hS : MeasurableSet S := isClosed_le continuous_norm continuous_const |>.measurableSet
  let c : ℝ := (C/t^N)*Real.exp (-‖z‖^2/(32*t))
  have hc : 0 ≤ c := by dsimp [c]; positivity
  calc
    _ ≤ ∫ w in Sᶜ, c*(Real.exp (-‖w‖^2/(8*t))*F w) ∂ν := by
      apply setIntegral_mono_on h0.integrableOn ((h1.const_mul c).integrableOn) hS.compl
      intro w hw
      change ¬ ‖w‖ ≤ ‖z‖/2 at hw
      have hw' : ‖z‖/2 ≤ ‖w‖ := (lt_of_not_ge hw).le
      have he := heat_exponent_split (norm_nonneg z) hw' ht
      rw [hρ₀]
      have hC' : 0 ≤ C/t^N := div_nonneg hC (Real.rpow_nonneg ht.le _)
      calc
        _ ≤ ((C/t^N)*(Real.exp (-‖z‖^2/(32*t))*Real.exp (-‖w‖^2/(8*t))))*F w :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hC') (hF w)
        _ = _ := by dsimp [c]; ring
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral h1 (ae_of_all _ (fun w => mul_nonneg (Real.exp_pos _).le (hF w)))) hc
end HardyShortTime
