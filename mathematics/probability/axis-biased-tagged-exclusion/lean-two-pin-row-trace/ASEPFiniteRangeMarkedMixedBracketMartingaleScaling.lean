import ASEPFiniteRangeMarkedMixedBracketFiniteHistory
import ASEPFiniteRangeMarkedPastEventEqualityExtension
import ASEPActualPalmMarkedMixedBracketMartingaleScaling
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedMixedBracketProductMartingale (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    (∀t,@StronglyMeasurable _ _ _ ((asepFiniteRangeMarkedNaturalPast D) t) (asepFiniteRangeMarkedMixedProductMinusBracket D ρ p i V g t))∧
    (∀t,Integrable (asepFiniteRangeMarkedMixedProductMinusBracket D ρ p i V g t) μ)∧
    ∀s t:NNReal,s≤t→∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ ((asepFiniteRangeMarkedNaturalPast D) s) B→
      (∫a in B,asepFiniteRangeMarkedMixedProductMinusBracket D ρ p i V g t a ∂μ)=
      ∫a in B,asepFiniteRangeMarkedMixedProductMinusBracket D ρ p i V g s a ∂μ:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  have hI (t:NNReal):Integrable (asepFiniteRangeMarkedMixedProductMinusBracket D ρ p i V g t) μ:=
    ((asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i t).integrable_mul
      (asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g t)).sub (asepFiniteRangeMarkedMixedBracketIntegrable D ρ hρ hρ1 p hp hpos i V g t)
  refine ⟨fun t=>?_,hI,fun s t hst=>?_⟩
  · exact ((asepFiniteRangeMarkedCompensatedCountAdapted D p i t).mul (asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p V g t)).sub
      (asepFiniteRangeMarkedAdaptedSupIntegralMeasurable D _ t)
  · exact asepFiniteRangeMarkedPastEventEqualityExtension D μ s _ _ (hI t) (hI s)
      (asepFiniteRangeMarkedMixedBracketFiniteHistoryMartingale D hD ρ hρ hρ1 p hp hpos i V g hg hR s t hst)

theorem asepFiniteRangeMarkedMixedBracketScalingL2 (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    Tendsto (fun T:ℝ=>∫a,(T⁻¹*asepFiniteRangeMarkedMixedBracket D ρ p i V g T.toNNReal a-
      asepFiniteRangePhysicalMixedTagMean D ρ hρ hρ1 p i V g)^2
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  let U:=asepFiniteRangeMarkedMixedBracketSupport D i V
  let b:=asepFiniteRangeMarkedMixedBracketCoeff D ρ p i g
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) U (actualPalmCylinderCenteredCoeff b)
  have hb:∀B,¬B⊆U→b B=0:=asepFiniteRangeMarkedMixedBracketCoeffSupport D ρ p i V g hg
  have hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) U b η).im=0:=by
    intro η
    unfold U b
    rw [asepFiniteRangeMarkedMixedBracketCoeffEval D ρ hρ hρ1 p i V g hg,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,hR,hR]
    ring
  have hIm:(b ∅).im=0:=actualPalmCylinderRealMeanImaginaryZero ρ hρ hρ1 U b hb hReal
  have hF:∀η,(F.1 η).im=0:=by
    intro η
    unfold F
    rw [actualPalmSupCylinderClosedVectorEval,actualPalmCylinderCenteredCoeffEval,Complex.sub_im,hReal,hIm,sub_zero]
  have hC:=actualPalmCylinderCenteredCoefficientZero ρ hρ hρ1 U b hb
  have HH:=asepFiniteRangeMarkedCenteredEnvTimeAverageL2 ρ hρ hρ1 D hD p hp hpos F hF hC
  apply HH.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [asepFiniteRangeMarkedMixedBracketExactAE D ρ hρ hρ1 p hp hpos i V g] with a ha
  have hE:=asepFiniteRangeMarkedCenteredCylinderTimeIntegral D ρ U b a T hT.le
  change asepFiniteRangeMarkedEnvTimeIntegral D F a T=asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedMixedBracketObs D ρ p i V g) 0 T.toNNReal a-T*(b ∅).re at hE
  rw [hE,ha T.toNNReal]
  have hm:(b ∅).re=asepFiniteRangePhysicalMixedTagMean D ρ hρ hρ1 p i V g:=by
    rw [asepFiniteRangePhysicalMixedTagMeanCoefficient D ρ hρ hρ1 p i V g hg]
    unfold b asepFiniteRangeMarkedMixedBracketCoeff
    simp [Complex.mul_re]
  rw [←hm]
  let C:ℝ:=(b ∅).re
  let I:ℝ:=asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedMixedBracketObs D ρ p i V g) 0 T.toNNReal a
  change T⁻¹^2*(I-T*C)^2=(T⁻¹*I-C)^2
  field_simp

#print axioms asepFiniteRangeMarkedMixedBracketProductMartingale
#print axioms asepFiniteRangeMarkedMixedBracketScalingL2
end
end ASEPTwoPin
