import HardySingularMoment
open Set MeasureTheory
namespace HardyShortTime

theorem inverse_square_full_join {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (z : E) (hz : 0 < ‖z‖)
    (hneg : MeasurePreserving (fun w : E => -w) μ μ)
    {b D t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hD : 0 ≤ D)
    (hI : Integrable (fun w => inner ℝ z w) μ)
    (hV : Integrable (fun w => ‖w‖^2) μ)
    (hVb : (∫ w, ‖w‖^2 ∂μ) ≤ b*t)
    (hK : Integrable (fun w => 1/‖z+w‖^2-1/‖z‖^2) μ)
    (htail : (∫ w in {w : E | ‖w‖ ≤ ‖z‖/2}ᶜ,
      |1/‖z+w‖^2-1/‖z‖^2| ∂μ) ≤ D*(Real.exp (-‖z‖^2/(32*t))*(1/‖z‖^2+1/t))) :
    |∫ w, (1/‖z+w‖^2-1/‖z‖^2) ∂μ| ≤ (26*b+4096*D)/‖z‖^4 := by
  let S : Set E := {w | ‖w‖ ≤ ‖z‖/2}
  have hS : MeasurableSet S := isClosed_le continuous_norm continuous_const |>.measurableSet
  let f : E → ℝ := fun w => 1/‖z+w‖^2-1/‖z‖^2
  have hb : 0 ≤ b := by
    have hbt := (integral_nonneg (fun w : E => sq_nonneg ‖w‖)).trans hVb
    exact nonneg_of_mul_nonneg_left hbt ht
  have hc := inverse_square_core μ hneg z hz hK.integrableOn hI.integrableOn hV.integrableOn
  have hv := setIntegral_le_integral hV (ae_of_all _ (fun w : E => sq_nonneg ‖w‖)) (s := S)
  have hn : |∫ w in S, f w ∂μ| ≤ 26*b/‖z‖^4 := calc
    _ ≤ (26/‖z‖^4)*(b*t) := hc.trans (mul_le_mul_of_nonneg_left (hv.trans hVb) (by positivity))
    _ ≤ (26/‖z‖^4)*b := by gcongr; exact mul_le_of_le_one_right hb ht1
    _ = _ := by ring
  have hfar : |∫ w in Sᶜ, f w ∂μ| ≤ 4096*D/‖z‖^4 := calc
    _ ≤ _ := abs_integral_le_integral_abs
    _ ≤ _ := htail
    _ ≤ D*(4096/‖z‖^4) := mul_le_mul_of_nonneg_left (heat_tail_with_singular_moment hz ht ht1) hD
    _ = _ := by ring
  change |∫ w, f w ∂μ| ≤ _
  rw [← integral_add_compl hS hK]
  exact (abs_add_le _ _).trans ((add_le_add hn hfar).trans_eq (add_div _ _ _).symm)

end HardyShortTime
