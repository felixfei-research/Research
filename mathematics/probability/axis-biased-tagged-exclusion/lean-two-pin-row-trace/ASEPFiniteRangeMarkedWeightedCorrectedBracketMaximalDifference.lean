import ASEPFiniteRangeMarkedWeightedCorrectedBracketExpectedDifference
import ASEPActualPalmMarkedCorrectedBracketMaximalDifference
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem asepFiniteRangeMarkedWeightedCorrectedBracketMaximalDifference (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (hRg:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (hRh:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h η).im=0) (T:NNReal) (e δ:ℝ) (he:0<e) (hδ:0<δ):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos
    let q:=asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg
    let r:=asepFiniteRangeMarkedCylinderGraphVector D ρ p W h hh
    let A:=asepFiniteRangeWeightedRawTagArrowField ρ D p k
    μ {a | ∃t:NNReal,t≤T∧δ < |asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g t a-asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k W h t a| }≤
       ENNReal.ofReal ((T:ℝ)*(e*(‖A+G q‖^2+‖A+G r‖^2)+e⁻¹*‖G q-G r‖^2)/δ):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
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
  let M:=fun a=>e*(B T a+C T a)+e⁻¹*R0 T a
  obtain ⟨hBT,hBm⟩:=asepFiniteRangeMarkedWeightedCorrectedBracketIntegrableMean D hD ρ hρ hρ1 p hp hpos k V g hg hRg T
  obtain ⟨hCT,hCm⟩:=asepFiniteRangeMarkedWeightedCorrectedBracketIntegrableMean D hD ρ hρ hρ1 p hp hpos k W h hh hRh T
  have hR0:Integrable (R0 T) μ:=asepFiniteRangeMarkedCylinderBracketIntegrable D ρ hρ hρ1 p hp hpos (V∪W) d T
  have hDm:=asepFiniteRangeMarkedCylinderBracketMean D hD ρ hρ hρ1 p hp hpos (V∪W) d hd hRd T
  rw [hq,map_sub] at hDm
  change Integrable (B T) μ at hBT
  change Integrable (C T) μ at hCT
  change (∫a,B T a ∂μ)=(T:ℝ)*‖A+G q‖^2 at hBm
  change (∫a,C T a ∂μ)=(T:ℝ)*‖A+G r‖^2 at hCm
  change (∫a,R0 T a ∂μ)=(T:ℝ)*‖G q-G r‖^2 at hDm
  have hBC:Integrable (fun a=>B T a+C T a) μ:=hBT.add hCT
  have hBCe:Integrable (fun a=>e*(B T a+C T a)) μ:=hBC.const_mul e
  have hDe:Integrable (fun a=>e⁻¹*R0 T a) μ:=hR0.const_mul e⁻¹
  have hM:Integrable M μ:=hBCe.add hDe
  have hMean:(∫a,M a ∂μ)=(T:ℝ)*(e*(‖A+G q‖^2+‖A+G r‖^2)+e⁻¹*‖G q-G r‖^2):=by
    unfold M
    rw [integral_add hBCe hDe,integral_const_mul,integral_const_mul,integral_add hBT hCT,hBm,hCm,hDm]
    ring
  have hBound:=asepFiniteRangeMarkedWeightedCorrectedBracketUniformDifference D ρ hρ hρ1 p hp hpos k V W g h hg hh hRg hRh e he
  have hNonneg:0≤ᶠ[ae μ] M:=by
    filter_upwards [hBound] with a ha
    exact (abs_nonneg _).trans (ha T T le_rfl)
  have hMarkov:=mul_meas_ge_le_integral_of_nonneg hNonneg hM δ
  rw [hMean] at hMarkov
  have hLe:(μ.real {a|δ≤M a})≤(T:ℝ)*(e*(‖A+G q‖^2+‖A+G r‖^2)+e⁻¹*‖G q-G r‖^2)/δ:=by
    apply (le_div_iff₀ hδ).mpr;linarith only [hMarkov]
  apply le_trans (b:=(μ {a|δ≤M a}))
  · apply measure_mono_ae
    filter_upwards [hBound] with a ha
    intro ⟨t,ht,hδt⟩
    exact (hδt.trans_le (ha T t ht)).le
  · rw [←ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hLe

#print axioms asepFiniteRangeMarkedWeightedCorrectedBracketMaximalDifference
end
end ASEPTwoPin
