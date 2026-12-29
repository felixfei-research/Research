import ASEPFiniteRangeMarkedCenteredVacancy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedCenteredRateTimeIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (i:{z:Site // z∈D})
    (a:(ASEPFiniteRangeMarkedRealTimePath D)) (T:ℝ) (hT:0≤T):
    asepFiniteRangeMarkedEnvTimeIntegral D (asepFiniteRangeCenteredVacancySup ρ p i) a T=
      asepFiniteRangeMarkedIntegratedRate D p i 0 T.toNNReal a-T*(p i*(1-ρ)):=by
  unfold asepFiniteRangeMarkedEnvTimeIntegral asepFiniteRangeMarkedEnvRealObs asepFiniteRangeMarkedIntegratedRate
  rw [Real.coe_toNNReal _ hT]
  simp_rw [asepFiniteRangeCenteredVacancySupEval ρ hρ hρ1 p i,Complex.ofReal_re,zero_add]
  change (∫s in 0..T,asepFiniteRangeMarkedRate D p i (asepFiniteRangeMarkedJointRegularization D a s.toNNReal)-p i*(1-ρ))=_
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  · have H:=asepFiniteRangeMarkedRateIntervalIntegrable D p hp i 0 T.toNNReal a
    rw [Real.coe_toNNReal _ hT] at H
    simpa only [zero_add] using H
  · exact intervalIntegrable_const

theorem asepFiniteRangeMarkedRawBracketScalingL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (i j:{z:Site // z∈D}):
    Tendsto (fun T:ℝ=>∫a,(T⁻¹*asepFiniteRangeMarkedRawCountBracket D p i j T.toNNReal a-
      (if i=j then p i*(1-ρ) else 0))^2 ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  by_cases hij:i=j
  · subst j
    apply (asepFiniteRangeMarkedCenteredEnvTimeAverageL2 ρ hρ hρ1 D hD p hp hpos
      (asepFiniteRangeCenteredVacancySup ρ p i) (fun η=>by rw [asepFiniteRangeCenteredVacancySupEval ρ hρ hρ1 p i];simp)
      (asepFiniteRangeCenteredVacancyCoeffZero ρ hρ hρ1 p i)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [asepFiniteRangeMarkedAdaptedCumulativeRateExactAE D ρ hρ hρ1 p hp i T.toNNReal] with a ha
    rw [asepFiniteRangeMarkedCenteredRateTimeIntegral ρ hρ hρ1 D p hp i a T hT.le]
    simp [asepFiniteRangeMarkedRawCountBracket,ha]
    field_simp
    <;> ring
  · simp [asepFiniteRangeMarkedRawCountBracket,hij,tendsto_const_nhds]

#print axioms asepFiniteRangeMarkedCenteredRateTimeIntegral
#print axioms asepFiniteRangeMarkedRawBracketScalingL2
end
end ASEPTwoPin
