import ASEPFiniteRangeMarkedWeightedCorrectedBracketMean
import ASEPFiniteRangeMarkedWeightedCorrectedBracketPath
import ASEPActualPalmMarkedCorrectedBracketScaling
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem asepFiniteRangeMarkedWeightedCorrectedBracketScalingL2 (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    Tendsto (fun T:ℝ=>∫a,(T⁻¹*asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g T.toNNReal a-
      ‖asepFiniteRangeWeightedRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2)^2
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  let U:=asepFiniteRangeMarkedWeightedCorrectedBracketSupport D V
  let b:=asepFiniteRangeMarkedWeightedCorrectedBracketCoeff D ρ p k V g
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) U (actualPalmCylinderCenteredCoeff b)
  have hb:∀B,¬B⊆U→b B=0:=asepFiniteRangeMarkedWeightedCorrectedBracketCoeffSupport D ρ p k V g
  have hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) U b η).im=0:=by
    intro η
    unfold U b
    rw [asepFiniteRangeMarkedWeightedCorrectedBracketCoeffEval D ρ hρ hρ1 p k V g hg hR,Complex.ofReal_im]
  have hIm: (b ∅).im=0:=actualPalmCylinderRealMeanImaginaryZero ρ hρ hρ1 U b hb hReal
  have hF:∀η,(F.1 η).im=0:=by
    intro η
    unfold F
    rw [actualPalmSupCylinderClosedVectorEval,actualPalmCylinderCenteredCoeffEval,Complex.sub_im,hReal,hIm,sub_zero]
  have hC:=actualPalmCylinderCenteredCoefficientZero ρ hρ hρ1 U b hb
  have H:=asepFiniteRangeMarkedCenteredEnvTimeAverageL2 ρ hρ hρ1 D hD p hp hpos F hF hC
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [asepFiniteRangeMarkedWeightedCorrectedBracketObsIntegralAE D ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
  have hE:=asepFiniteRangeMarkedCenteredCylinderTimeIntegral D ρ U b a T hT.le
  change asepFiniteRangeMarkedEnvTimeIntegral D F a T=asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedWeightedCorrectedBracketObs D ρ p k V g) 0 T.toNNReal a-T*(b ∅).re at hE
  rw [hE,ha T.toNNReal]
  have hm:(b ∅).re=‖asepFiniteRangeWeightedRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2:=asepFiniteRangeMarkedWeightedCorrectedBracketCoeffMean D hD ρ hρ hρ1 p hp hpos k V g hg hR
  rw [←hm]
  let C:ℝ:=(b ∅).re
  let I:ℝ:=asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedWeightedCorrectedBracketObs D ρ p k V g) 0 T.toNNReal a
  change T⁻¹^2*(I-T*C)^2=(T⁻¹*I-C)^2
  field_simp
  <;> ring


#print axioms asepFiniteRangeMarkedWeightedCorrectedBracketScalingL2
end
end ASEPTwoPin
