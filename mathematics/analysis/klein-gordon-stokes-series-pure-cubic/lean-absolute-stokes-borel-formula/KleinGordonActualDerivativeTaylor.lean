import KleinGordonActualDerivativeLogDisk

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1400000

noncomputable def derivativeModeSeries (c : ℕ→ℂ) (n : ℤ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  ((wienerCoordinate n).comp (ContinuousLinearMap.apply ℂ Wiener (1:ℂ))).compFormalMultilinearSeries
    (sourceWienerSeries c).derivSeries

theorem derivativeModeSeries_coeff (c : ℕ→ℂ) (n : ℤ) (m : ℕ) :
    derivativeModeSeries c n m (fun _=>1) = ((m+1:ℕ):ℂ)*borelSource c (constructedBorel c) (m+1) n := by
  unfold derivativeModeSeries
  rw [ContinuousLinearMap.compFormalMultilinearSeries_apply']
  change (wienerCoordinate n) ((sourceWienerSeries c).derivSeries m (fun _=>1) 1) = _
  rw [FormalMultilinearSeries.derivSeries_apply_diag]
  simp [sourceWienerSeries,wienerSeries,ContinuousMultilinearMap.mkPiRing_apply,toWiener_apply,wienerCoordinate_apply,nsmul_eq_mul]

theorem actual_derivative_mode_power_series (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (r : ℝ≥0) (hr : 0<r) (hrμ : (r:ℝ)<firstOddResonance) (n : ℤ) :
    HasFPowerSeriesOnBall (fun z=>deriv (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)) z n)
      (derivativeModeSeries c n) 0 r := by
  let G := nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)
  have h := actual_source_power_series_on_subdisk c C q hc3 hC hq hc r hr hrμ
  have hd := ((wienerCoordinate n).comp (ContinuousLinearMap.apply ℂ Wiener (1:ℂ))).comp_hasFPowerSeriesOnBall h.fderiv
  exact hd

theorem actual_derivative_coefficients_inside_disk (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (z : ℂ) (hz : ‖z‖<firstOddResonance) (n : ℤ) :
    HasSum (fun m=>z^m*(((m+1:ℕ):ℂ)*borelSource c (constructedBorel c) (m+1) n))
      (deriv (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)) z n) := by
  let r : ℝ≥0 := ⟨(‖z‖+firstOddResonance)/2,by linarith [norm_nonneg z,firstOddResonance_range.1]⟩
  have hr : 0<r := by exact_mod_cast (show 0<(r:ℝ) by dsimp [r];linarith [norm_nonneg z,firstOddResonance_range.1])
  have hrμ : (r:ℝ)<firstOddResonance := by dsimp [r];linarith
  have hP := actual_derivative_mode_power_series c C q hc3 hC hq hc r hr hrμ n
  have hzb : z∈EMetric.ball (0:ℂ) (r:ℝ≥0∞) := by
    rw [EMetric.mem_ball,edist_dist,dist_zero_right,←ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hr)).2 (by dsimp [r];linarith)
  have h := hP.hasSum hzb
  have he : ∀ m : ℕ, derivativeModeSeries c n m (fun _=>z)=z^m*(((m+1:ℕ):ℂ)*borelSource c (constructedBorel c) (m+1) n) := by
    intro m
    have hm := ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (derivativeModeSeries c n m)
    rw [←hm,ContinuousMultilinearMap.mkPiRing_apply,derivativeModeSeries_coeff]
    simp [Finset.prod_const,smul_eq_mul]
  simpa only [he,zero_add] using h

end KGActual
#print axioms KGActual.actual_derivative_mode_power_series
#print axioms KGActual.actual_derivative_coefficients_inside_disk
