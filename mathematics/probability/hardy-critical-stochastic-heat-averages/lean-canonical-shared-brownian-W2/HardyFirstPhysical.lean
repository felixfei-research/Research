import HardyDensityNormalized
open Set MeasureTheory
namespace HardyShortTime

/-- The complete pointwise first-chaos heat smoothing error, using the
actual doubled-time density and its normalized mass. The heat-law and
Lebesgue polar moments are independent raw Gaussian facts. -/
theorem physical_first_covariance_kernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (vol μ : Measure E) (z : E) (hz : 0 < ‖z‖)
    {C N t b M : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hneg : MeasurePreserving (fun w : E => -w) μ μ)
    (hI : Integrable (fun w => inner ℝ z w) μ)
    (hV : Integrable (fun w => ‖w‖^2) μ)
    (hVb : (∫ w, ‖w‖^2 ∂μ) ≤ b*t)
    (hK : Integrable (fun w => 1/‖z+w‖^2-1/‖z‖^2) μ)
    (h0 : Integrable (fun w => heatD C N t w * |1/‖z+w‖^2-1/‖z‖^2|) vol)
    (h1 : Integrable (fun w => heatD C N (2*t) w * |1/‖z+w‖^2-1/‖z‖^2|) vol)
    (hq : Integrable (fun w => heatD C N (2*t) w / ‖z+w‖^2) vol)
    (hρ : Integrable (heatD (E:=E) C N (2*t)) vol)
    (hmass : (∫ w, heatD C N (2*t) (w:E) ∂vol) = 1)
    (hsing : (∫ w, heatD C N (2*t) w / ‖z+w‖^2 ∂vol) ≤ M/t)
    (hLaw : (∫ w in {w : E | ‖w‖ ≤ ‖z‖/2}ᶜ, |1/‖z+w‖^2-1/‖z‖^2| ∂μ) =
      ∫ w in {w : E | ‖w‖ ≤ ‖z‖/2}ᶜ, heatD C N t w * |1/‖z+w‖^2-1/‖z‖^2| ∂vol) :
    |∫ w, (1/‖z+w‖^2-1/‖z‖^2) ∂μ| ≤
      (26*b+4096*(2^N*(M+1)))/‖z‖^4 := by
  let F : E → ℝ := fun w => |1/‖z+w‖^2-1/‖z‖^2|
  have hnorm : (∫ w, heatD C N (2*t) w * F w ∂vol) ≤ M/t + 1/‖z‖^2 := calc
    _ ≤ ∫ w, heatD C N (2*t) w / ‖z+w‖^2 +
        (1/‖z‖^2)*heatD C N (2*t) w ∂vol := by
      apply integral_mono h1 (hq.add (hρ.const_mul _))
      intro w
      have hρ0 : 0 ≤ heatD C N (2*t) w := by unfold heatD; positivity
      have hs := abs_sub (1/‖z+w‖^2) (1/‖z‖^2)
      rw [abs_of_nonneg (by positivity : 0 ≤ 1/‖z+w‖^2),
        abs_of_nonneg (by positivity : 0 ≤ 1/‖z‖^2)] at hs
      change heatD C N (2*t) w * F w ≤ _
      calc
        _ ≤ heatD C N (2*t) w * (1/‖z+w‖^2+1/‖z‖^2) :=
          mul_le_mul_of_nonneg_left hs hρ0
        _ = _ := by simp only [Pi.add_apply]; ring
    _ ≤ _ := by
      rw [integral_add hq (hρ.const_mul _), integral_const_mul, hmass, mul_one]
      exact add_le_add_right hsing _
  apply inverse_square_full_join μ z hz hneg ht ht1 (show 0 ≤ (2:ℝ)^N*(M+1) by positivity)
    hI hV hVb hK
  rw [hLaw]
  refine (density_outside_bound vol hC ht z F (fun _ => abs_nonneg _) h0 h1).trans ?_
  refine (mul_le_mul_of_nonneg_left hnorm (by positivity)).trans ?_
  have hq' : M/t+1/‖z‖^2 ≤ (M+1)*(1/‖z‖^2+1/t) := by
    have ha : 0 ≤ M*(1/‖z‖^2) := by positivity
    have hb : 0 ≤ (1:ℝ)/t := by positivity
    rw [div_eq_mul_inv M, one_div, one_div] at *
    nlinarith
  calc
    _ ≤ 2^N * Real.exp (-‖z‖^2/(32*t))*((M+1)*(1/‖z‖^2+1/t)) :=
      mul_le_mul_of_nonneg_left hq' (by positivity)
    _ = _ := by ring
end HardyShortTime
