import HardyFirstPhysical
open Set MeasureTheory
namespace HardyShortTime

theorem time_average_of_covariance_tail (F : ℝ → ℝ) {D r : ℝ}
    (hD : 0 ≤ D) (hr : 0 < r)
    (hf : IntegrableOn F (Ioc (0:ℝ) 1) volume)
    (hb : ∀ t ∈ Ioc (0:ℝ) 1, |F t| ≤ D/r^4) :
    |∫ t in Ioc (0:ℝ) 1, F t| ≤ D/r^4 := by
  have hm : IntegrableOn (fun _ : ℝ => D/r^4) (Ioc (0:ℝ) 1) volume := by
    exact integrableOn_const (by rw [Real.volume_Ioc]; simp)
  refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on hf.abs hm measurableSet_Ioc hb).trans_eq ?_)
  rw [setIntegral_const, measureReal_def, Real.volume_Ioc]
  simp

theorem physical_covariance_time_tail {E : Type*} [NormedAddCommGroup E]
    (H : ℝ → E → ℝ) (z : E) {a D : ℝ}
    (hz : 0 < ‖z‖) (hD : 0 ≤ D)
    (hI : IntegrableOn (fun t => H t z - 1/‖z‖^2) (Ioc (0:ℝ) 1) volume)
    (hH : ∀ t ∈ Ioc (0:ℝ) 1, |H t z-1/‖z‖^2| ≤ D/‖z‖^4) :
    |∫ t in Ioc (0:ℝ) 1, a^2*(H t z-1/‖z‖^2)| ≤ a^2*D/‖z‖^4 := by
  rw [integral_const_mul,abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ a^2*(D/‖z‖^4) := mul_le_mul_of_nonneg_left
      (time_average_of_covariance_tail _ hD hz hI hH) (sq_nonneg _)
    _ = _ := by ring
end HardyShortTime
