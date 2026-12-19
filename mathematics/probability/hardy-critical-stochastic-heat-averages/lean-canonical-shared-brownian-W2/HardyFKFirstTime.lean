import HardyFKLocal
open Set MeasureTheory
namespace HardyShortTime

/-- The actual integrated-potential expectation is used on the left, not a
separately chosen covariance kernel. The raw Fubini identity names the
time law of the same potential. -/
theorem first_fk_time_adapter {a r D Q : ℝ}
    (hr : 0 < r) (hD : 0 ≤ D) (H : ℝ → ℝ)
    (hH : IntegrableOn H (Ioc (0:ℝ) 1) volume)
    (htime : Q = a^2*(∫ t in Ioc (0:ℝ) 1,H t))
    (hpoint : ∀ t ∈ Ioc (0:ℝ) 1, |H t-1/r^2| ≤ D/r^4) :
    |fkDiff a r Q| ≤ a^2*D/r^4 := by
  have hc : IntegrableOn (fun _ : ℝ => 1/r^2) (Ioc (0:ℝ) 1) volume :=
    integrableOn_const (by rw [Real.volume_Ioc]; simp)
  have hc1 : (∫ _t in Ioc (0:ℝ) 1,1/r^2) = 1/r^2 := by
    rw [setIntegral_const,measureReal_def,Real.volume_Ioc]
    simp
  have he : (∫ t in Ioc (0:ℝ) 1,H t-1/r^2) = (∫ t in Ioc (0:ℝ) 1,H t) - 1/r^2 := by
    rw [integral_sub hH hc,hc1]
  have htime' : fkDiff a r Q = a^2*(∫ t in Ioc (0:ℝ) 1,H t-1/r^2) := by
    rw [fkDiff,htime,he]
    ring
  rw [htime',abs_mul,abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ a^2*(D/r^4) := mul_le_mul_of_nonneg_left
      (time_average_of_covariance_tail _ hD hr (hH.sub hc) hpoint) (sq_nonneg _)
    _ = _ := by ring

end HardyShortTime
