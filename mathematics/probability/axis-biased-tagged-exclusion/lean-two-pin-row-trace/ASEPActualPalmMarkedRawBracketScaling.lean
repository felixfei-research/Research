import ASEPActualPalmMarkedCenteredVacancy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedCenteredRateTimeIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (i:Fin 4)
    (a:ActualPalmMarkedRealTimePath) (T:ℝ) (hT:0≤T):
    actualPalmMarkedEnvTimeIntegral (actualPalmCenteredVacancySup ρ p i) a T=
      actualPalmMarkedIntegratedRate p i 0 T.toNNReal a-T*(p i*(1-ρ)):=by
  unfold actualPalmMarkedEnvTimeIntegral actualPalmMarkedEnvRealObs actualPalmMarkedIntegratedRate
  rw [Real.coe_toNNReal _ hT]
  simp_rw [actualPalmCenteredVacancySupEval ρ hρ hρ1 p i,Complex.ofReal_re,zero_add]
  change (∫s in 0..T,actualPalmMarkedRate p i (actualPalmMarkedJointRegularization a s.toNNReal)-p i*(1-ρ))=_
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  · have H:=actualPalmMarkedRateIntervalIntegrable p hp i 0 T.toNNReal a
    rw [Real.coe_toNNReal _ hT] at H
    simpa only [zero_add] using H
  · exact intervalIntegrable_const

theorem actualPalmMarkedRawBracketScalingL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i j:Fin 4):
    Tendsto (fun T:ℝ=>∫a,(T⁻¹*actualPalmMarkedRawCountBracket p i j T.toNNReal a-
      (if i=j then p i*(1-ρ) else 0))^2 ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  by_cases hij:i=j
  · subst j
    apply (actualPalmMarkedCenteredEnvTimeAverageL2 ρ hρ hρ1 p hp hpos
      (actualPalmCenteredVacancySup ρ p i) (fun η=>by rw [actualPalmCenteredVacancySupEval ρ hρ hρ1 p i];simp)
      (actualPalmCenteredVacancyCoeffZero ρ hρ hρ1 p i)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [actualPalmMarkedAdaptedCumulativeRateExactAE ρ hρ hρ1 p hp hpos i T.toNNReal] with a ha
    rw [actualPalmMarkedCenteredRateTimeIntegral ρ hρ hρ1 p hp i a T hT.le]
    simp [actualPalmMarkedRawCountBracket,ha]
    field_simp
    <;> ring
  · simp [actualPalmMarkedRawCountBracket,hij,tendsto_const_nhds]

#print axioms actualPalmMarkedCenteredRateTimeIntegral
#print axioms actualPalmMarkedRawBracketScalingL2
end
end ASEPTwoPin
