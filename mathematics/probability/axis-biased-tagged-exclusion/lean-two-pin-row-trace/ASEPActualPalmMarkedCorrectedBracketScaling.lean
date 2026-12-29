import ASEPActualPalmMarkedCorrectedBracketMean
import ASEPActualPalmMarkedCorrectedBracketPath
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem actualPalmMarkedCorrectedBracketScalingL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    Tendsto (fun T:ℝ=>∫a,(T⁻¹*actualPalmMarkedCorrectedCylinderBracket ρ p k V g T.toNNReal a-
      ‖actualPalmRawTagArrowField ρ p k+actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2)^2
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  let U:=actualPalmMarkedCorrectedBracketSupport V
  let b:=actualPalmMarkedCorrectedBracketCoeff ρ p k V g
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) U (actualPalmCylinderCenteredCoeff b)
  have hb:∀B,¬B⊆U→b B=0:=actualPalmMarkedCorrectedBracketCoeffSupport ρ p k V g
  have hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) U b η).im=0:=by
    intro η
    unfold U b
    rw [actualPalmMarkedCorrectedBracketCoeffEval ρ hρ hρ1 p k V g hg hR,Complex.ofReal_im]
  have hIm: (b ∅).im=0:=actualPalmCylinderRealMeanImaginaryZero ρ hρ hρ1 U b hb hReal
  have hF:∀η,(F.1 η).im=0:=by
    intro η
    unfold F
    rw [actualPalmSupCylinderClosedVectorEval,actualPalmCylinderCenteredCoeffEval,Complex.sub_im,hReal,hIm,sub_zero]
  have hC:=actualPalmCylinderCenteredCoefficientZero ρ hρ hρ1 U b hb
  have H:=actualPalmMarkedCenteredEnvTimeAverageL2 ρ hρ hρ1 p hp hpos F hF hC
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [actualPalmMarkedCorrectedBracketObsIntegralAE ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
  have hE:=actualPalmMarkedCenteredCylinderTimeIntegral ρ U b a T hT.le
  change actualPalmMarkedEnvTimeIntegral F a T=actualPalmMarkedSupIntegrated (actualPalmMarkedCorrectedBracketObs ρ p k V g) 0 T.toNNReal a-T*(b ∅).re at hE
  rw [hE,ha T.toNNReal]
  have hm:(b ∅).re=‖actualPalmRawTagArrowField ρ p k+actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2:=actualPalmMarkedCorrectedBracketCoeffMean ρ hρ hρ1 p hp hpos k V g hg hR
  rw [←hm]
  let C:ℝ:=(b ∅).re
  let I:ℝ:=actualPalmMarkedSupIntegrated (actualPalmMarkedCorrectedBracketObs ρ p k V g) 0 T.toNNReal a
  change T⁻¹^2*(I-T*C)^2=(T⁻¹*I-C)^2
  field_simp
  <;> ring


#print axioms actualPalmMarkedCorrectedBracketScalingL2
end
end ASEPTwoPin
