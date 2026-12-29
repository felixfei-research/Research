import ASEPFiniteRangeMarkedWeightedCompletedBracketUniformL1
import ASEPFiniteRangeMarkedWeightedCorrectedBracketScaling
import ASEPActualPalmMarkedBracketScalingL1Helper
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedWeightedCorrectedBracketScalingL1 (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    Tendsto (fun T:ℝ=>∫a,|T⁻¹*asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g T.toNNReal a-
      ‖asepFiniteRangeWeightedRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2|
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let B:=asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g
  let c:=‖asepFiniteRangeWeightedRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2
  let C:=asepFiniteRangeMarkedWeightedCorrectedBracketObs D ρ p k V g
  have hBt (T:NNReal):MemLp (B T) 2 μ:=by
    apply (asepFiniteRangeMarkedSupIntegratedL2 D μ C 0 T).ae_eq
    filter_upwards [asepFiniteRangeMarkedWeightedCorrectedBracketObsIntegralAE D ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
    exact (ha T).symm
  have hF (T:ℝ):MemLp (fun a=>T⁻¹*B T.toNNReal a-c) 2 μ:=((hBt T.toNNReal).const_mul _).sub (memLp_const _)
  exact actualPalmProbabilityIntegralAbsFromSquare μ atTop _ hF (asepFiniteRangeMarkedWeightedCorrectedBracketScalingL2 D hD ρ hρ hρ1 p hp hpos k V g hg hR)
#print axioms asepFiniteRangeMarkedWeightedCorrectedBracketScalingL1
end
end ASEPTwoPin
