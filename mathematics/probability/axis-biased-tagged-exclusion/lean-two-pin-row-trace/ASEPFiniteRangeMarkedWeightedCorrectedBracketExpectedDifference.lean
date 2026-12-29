import ASEPFiniteRangeMarkedWeightedCorrectedBracketUniformDifference
import ASEPFiniteRangeMarkedWeightedCorrectedBracketMean
import ASEPActualPalmMarkedCorrectedBracketExpectedDifference
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem asepFiniteRangeMarkedWeightedCorrectedBracketIntegrableMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let B:=asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g
    Integrable (B T) μ ∧
      (∫a,B T a ∂μ)=(T:ℝ)*‖asepFiniteRangeWeightedRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let C:=asepFiniteRangeMarkedWeightedCorrectedBracketObs D ρ p k V g
  have he:asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g T=ᵐ[μ]asepFiniteRangeMarkedSupIntegrated D C 0 T:=by
    filter_upwards [asepFiniteRangeMarkedWeightedCorrectedBracketObsIntegralAE D ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
    exact ha T
  refine ⟨(asepFiniteRangeMarkedSupIntegratedIntegrable D μ C 0 T).congr he.symm,?_⟩
  rw [integral_congr_ae he]
  unfold C asepFiniteRangeMarkedWeightedCorrectedBracketObs
  rw [asepFiniteRangeMarkedEnvCylinderIntegratedMean D hD ρ hρ hρ1 p hp hpos _ _ (asepFiniteRangeMarkedWeightedCorrectedBracketCoeffSupport D ρ p k V g),asepFiniteRangeMarkedWeightedCorrectedBracketCoeffMean D hD ρ hρ hρ1 p hp hpos k V g hg hR]

theorem asepFiniteRangeMarkedWeightedCorrectedBracketDifferenceL1 (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (hRg:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (hRh:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h η).im=0) (T t:NNReal) (ht:t≤T) (e:ℝ) (he:0<e):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
    let q:=asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg
    let r:=asepFiniteRangeMarkedCylinderGraphVector D ρ p W h hh
    let A:=asepFiniteRangeWeightedRawTagArrowField ρ D p k
    (∫a,|asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g t a-asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k W h t a| ∂μ)≤
       (T:ℝ)*(e*(‖A+G q‖^2+‖A+G r‖^2)+e⁻¹*‖G q-G r‖^2):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
  let q:=asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg
  let r:=asepFiniteRangeMarkedCylinderGraphVector D ρ p W h hh
  let A:=asepFiniteRangeWeightedRawTagArrowField ρ D p k
  let d:=fun B:Finset Site=>g B-h B
  have hd:=actualPalmCylinderUnionSubSupport V W g h hg hh
  have hRd:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (V∪W) d η).im=0:=by
    intro η
    change (actualCylinderEval ρ _ (V∪W) (fun B=>g B-h B) η).im=0
    rw [congrFun (actualPalmCylinderUnionSubEval ρ _ V W g h hg hh) η,Pi.sub_apply,Complex.sub_im,hRg,hRh,sub_self]
  have hq:asepFiniteRangeMarkedCylinderGraphVector D ρ p (V∪W) d hd=q-r:=by
    apply Subtype.ext
    change (actualPalmCylinderLp (V∪W) d hd,asepFiniteRangeCylinderGeneratorLp ρ D p (V∪W) d hd)=_
    rw [actualPalmCylinderUnionSubLp V W g h hg hh,asepFiniteRangeCylinderUnionSubGeneratorLp D ρ hρ hρ1 p V W g h hg hh]
    rfl
  let B:=asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g
  let C:=asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k W h
  let R0:=asepFiniteRangeMarkedCylinderBracket D ρ p (V∪W) d
  obtain ⟨hBT,hBm⟩:=asepFiniteRangeMarkedWeightedCorrectedBracketIntegrableMean D hD ρ hρ hρ1 p hp hpos k V g hg hRg T
  obtain ⟨hCT,hCm⟩:=asepFiniteRangeMarkedWeightedCorrectedBracketIntegrableMean D hD ρ hρ hρ1 p hp hpos k W h hh hRh T
  have hBt:Integrable (B t) μ:=(asepFiniteRangeMarkedWeightedCorrectedBracketIntegrableMean D hD ρ hρ hρ1 p hp hpos k V g hg hRg t).1
  have hCt:Integrable (C t) μ:=(asepFiniteRangeMarkedWeightedCorrectedBracketIntegrableMean D hD ρ hρ hρ1 p hp hpos k W h hh hRh t).1
  have hR0:Integrable (R0 T) μ:=asepFiniteRangeMarkedCylinderBracketIntegrable D ρ hρ hρ1 p hp hpos (V∪W) d T
  have hDm:=asepFiniteRangeMarkedCylinderBracketMean D hD ρ hρ hρ1 p hp hpos (V∪W) d hd hRd T
  rw [hq,map_sub] at hDm
  have hbound:=asepFiniteRangeMarkedWeightedCorrectedBracketUniformDifference D ρ hρ hρ1 p hp hpos k V W g h hg hh hRg hRh e he
  have hI:(∫a,|B t a-C t a| ∂μ)≤∫a,e*(B T a+C T a)+e⁻¹*R0 T a ∂μ:=by
    apply integral_mono_ae (hBt.sub hCt).abs (((hBT.add hCT).const_mul e).add (hR0.const_mul e⁻¹))
    filter_upwards [hbound] with a ha
    exact ha T t ht
  change Integrable (B T) μ at hBT
  change Integrable (C T) μ at hCT
  change (∫a,B T a ∂μ)=(T:ℝ)*‖A+G q‖^2 at hBm
  change (∫a,C T a ∂μ)=(T:ℝ)*‖A+G r‖^2 at hCm
  change (∫a,R0 T a ∂μ)=(T:ℝ)*‖G q-G r‖^2 at hDm
  have hBC:Integrable (fun a=>B T a+C T a) μ:=hBT.add hCT
  have hBCe:Integrable (fun a=>e*(B T a+C T a)) μ:=hBC.const_mul e
  have hDe:Integrable (fun a=>e⁻¹*R0 T a) μ:=hR0.const_mul e⁻¹
  rw [integral_add hBCe hDe,integral_const_mul,integral_const_mul,integral_add hBT hCT,hBm,hCm,hDm] at hI
  change (∫a,|B t a-C t a| ∂μ)≤(T:ℝ)*(e*(‖A+G q‖^2+‖A+G r‖^2)+e⁻¹*‖G q-G r‖^2)
  convert hI using 1 <;> ring
#print axioms asepFiniteRangeMarkedWeightedCorrectedBracketIntegrableMean
#print axioms asepFiniteRangeMarkedWeightedCorrectedBracketDifferenceL1
end
end ASEPTwoPin
