import KleinGordonSineSourceSymmetry

open scoped ENNReal NNReal
open Set Filter
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

/-- The actual source is represented by its original exact formal coefficient
series on every strict subdisk of the entire first-resonance disk. -/
theorem actual_source_power_series_on_subdisk (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (r : ℝ≥0) (hr : 0<r) (hrμ : (r:ℝ)<firstOddResonance) :
    HasFPowerSeriesOnBall (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc))
      (sourceWienerSeries c) 0 r := by
  let G := nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc)
  have hGa := actual_source_analytic_on_domain c C q hc3 hC hq hc
  have hD : DifferentiableOn ℂ G (Metric.closedBall 0 (r:ℝ)) := by
    intro z hz
    rw [Metric.mem_closedBall,dist_zero_right] at hz
    exact (hGa z (Or.inr (hz.trans_lt hrμ))).differentiableAt.differentiableWithinAt
  have hP := hD.hasFPowerSeriesOnBall hr
  obtain ⟨R,hR,_,hGr⟩ := actual_source_common_radius c C q hC hq hc
  have hradius : 0<(sourceWienerSeries c).radius :=
    lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by positivity : 0<1/R)) hGr
  have hg := (sourceWienerSeries c).hasFPowerSeriesOnBall hradius
  have hE := hP.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hg.hasFPowerSeriesAt
    (actual_source_germ_overlap c C q hc3 hC hq hc)
  rwa [hE] at hP

theorem actual_source_coefficients_inside_disk (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (z : ℂ) (hz : ‖z‖<firstOddResonance) (n : ℤ) :
    HasSum (fun m=>z^m*borelSource c (constructedBorel c) m n)
      (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc) z n) := by
  let r : ℝ≥0 := ⟨(‖z‖+firstOddResonance)/2,by linarith [norm_nonneg z,firstOddResonance_range.1]⟩
  have hr : 0<r := by exact_mod_cast (show 0<(r:ℝ) by dsimp [r];linarith [norm_nonneg z,firstOddResonance_range.1])
  have hrμ : (r:ℝ)<firstOddResonance := by dsimp [r];linarith
  have hP := actual_source_power_series_on_subdisk c C q hc3 hC hq hc r hr hrμ
  have hzb : z∈EMetric.ball (0:ℂ) (r:ℝ≥0∞) := by
    rw [EMetric.mem_ball,edist_dist,dist_zero_right]
    rw [← ENNReal.ofReal_coe_nnreal]; exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hr)).2 (by dsimp [r];linarith)
  have h := (wienerCoordinate n).hasSum (hP.hasSum hzb)
  simpa [sourceWienerSeries,wienerSeries,ContinuousMultilinearMap.mkPiRing_apply,toWiener_apply,wienerCoordinate_apply,lp.coeFn_smul] using h

end KGActual
#print axioms KGActual.actual_source_power_series_on_subdisk
#print axioms KGActual.actual_source_coefficients_inside_disk
