import ASEPActualPalmMarkedBracketScalingL1Helper
import ASEPActualPalmMarkedWeightedCorrectedBracketScaling
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedWeightedCorrectedBracketScalingL1 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    Tendsto (fun T:ℝ=>∫a,|T⁻¹*actualPalmMarkedWeightedCorrectedCylinderBracket ρ p k V g T.toNNReal a-
      ‖actualPalmWeightedRawTagArrowField ρ p k+actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2|
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let B:=actualPalmMarkedWeightedCorrectedCylinderBracket ρ p k V g
  let c:=‖actualPalmWeightedRawTagArrowField ρ p k+actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2
  let C:=actualPalmMarkedWeightedCorrectedBracketObs ρ p k V g
  have hBt (T:NNReal):MemLp (B T) 2 μ:=by
    apply (actualPalmMarkedSupIntegratedL2 μ C 0 T).ae_eq
    filter_upwards [actualPalmMarkedWeightedCorrectedBracketObsIntegralAE ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
    exact (ha T).symm
  have hF (T:ℝ):MemLp (fun a=>T⁻¹*B T.toNNReal a-c) 2 μ:=((hBt T.toNNReal).const_mul _).sub (memLp_const _)
  exact actualPalmProbabilityIntegralAbsFromSquare μ atTop _ hF (actualPalmMarkedWeightedCorrectedBracketScalingL2 ρ hρ hρ1 p hp hpos k V g hg hR)
#print axioms actualPalmMarkedWeightedCorrectedBracketScalingL1
end
end ASEPTwoPin
