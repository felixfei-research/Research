import ASEPActualPalmMarkedMixedBracketFiniteHistory
import ASEPActualPalmMarkedPastEventEqualityExtension
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedMixedBracketProductMartingale (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    (∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (actualPalmMarkedMixedProductMinusBracket ρ p i V g t))∧
    (∀t,Integrable (actualPalmMarkedMixedProductMinusBracket ρ p i V g t) μ)∧
    ∀s t:NNReal,s≤t→∀B:Set ActualPalmMarkedRealTimePath,@MeasurableSet _ (actualPalmMarkedNaturalPast s) B→
      (∫a in B,actualPalmMarkedMixedProductMinusBracket ρ p i V g t a ∂μ)=
      ∫a in B,actualPalmMarkedMixedProductMinusBracket ρ p i V g s a ∂μ:=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  have hI (t:NNReal):Integrable (actualPalmMarkedMixedProductMinusBracket ρ p i V g t) μ:=
    ((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i t).integrable_mul
      (actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g t)).sub (actualPalmMarkedMixedBracketIntegrable ρ hρ hρ1 p hp hpos i V g t)
  refine ⟨fun t=>?_,hI,fun s t hst=>?_⟩
  · exact ((actualPalmMarkedCompensatedCountAdapted p i t).mul (actualPalmMarkedEnvMartingaleAdapted ρ p V g t)).sub
      (actualPalmMarkedAdaptedSupIntegralMeasurable _ t)
  · exact actualPalmMarkedPastEventEqualityExtension μ s _ _ (hI t) (hI s)
      (actualPalmMarkedMixedBracketFiniteHistoryMartingale ρ hρ hρ1 p hp hpos i V g hg hR s t hst)

theorem actualPalmMarkedMixedBracketScalingL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    Tendsto (fun T:ℝ=>∫a,(T⁻¹*actualPalmMarkedMixedBracket ρ p i V g T.toNNReal a-
      actualPalmPhysicalMixedTagMean ρ hρ hρ1 p i V g)^2
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  let U:=actualPalmMarkedMixedBracketSupport i V
  let b:=actualPalmMarkedMixedBracketCoeff ρ p i g
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) U (actualPalmCylinderCenteredCoeff b)
  have hb:∀B,¬B⊆U→b B=0:=actualPalmMarkedMixedBracketCoeffSupport ρ p i V g hg
  have hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) U b η).im=0:=by
    intro η
    unfold U b
    rw [actualPalmMarkedMixedBracketCoeffEval ρ hρ hρ1 p i V g hg,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,hR,hR]
    ring
  have hIm:(b ∅).im=0:=actualPalmCylinderRealMeanImaginaryZero ρ hρ hρ1 U b hb hReal
  have hF:∀η,(F.1 η).im=0:=by
    intro η
    unfold F
    rw [actualPalmSupCylinderClosedVectorEval,actualPalmCylinderCenteredCoeffEval,Complex.sub_im,hReal,hIm,sub_zero]
  have hC:=actualPalmCylinderCenteredCoefficientZero ρ hρ hρ1 U b hb
  have HH:=actualPalmMarkedCenteredEnvTimeAverageL2 ρ hρ hρ1 p hp hpos F hF hC
  apply HH.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [actualPalmMarkedMixedBracketExactAE ρ hρ hρ1 p hp hpos i V g] with a ha
  have hE:=actualPalmMarkedCenteredCylinderTimeIntegral ρ U b a T hT.le
  change actualPalmMarkedEnvTimeIntegral F a T=actualPalmMarkedSupIntegrated (actualPalmMarkedMixedBracketObs ρ p i V g) 0 T.toNNReal a-T*(b ∅).re at hE
  rw [hE,ha T.toNNReal]
  have hm:(b ∅).re=actualPalmPhysicalMixedTagMean ρ hρ hρ1 p i V g:=by
    rw [actualPalmPhysicalMixedTagMeanCoefficient ρ hρ hρ1 p i V g hg]
    unfold b actualPalmMarkedMixedBracketCoeff
    simp [Complex.mul_re]
  rw [←hm]
  let C:ℝ:=(b ∅).re
  let I:ℝ:=actualPalmMarkedSupIntegrated (actualPalmMarkedMixedBracketObs ρ p i V g) 0 T.toNNReal a
  change T⁻¹^2*(I-T*C)^2=(T⁻¹*I-C)^2
  field_simp

#print axioms actualPalmMarkedMixedBracketProductMartingale
#print axioms actualPalmMarkedMixedBracketScalingL2
end
end ASEPTwoPin
