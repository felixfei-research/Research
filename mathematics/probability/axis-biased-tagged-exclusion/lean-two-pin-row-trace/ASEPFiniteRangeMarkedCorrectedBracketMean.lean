import ASEPFiniteRangeMarkedCorrectedBracketObs
import ASEPActualPalmMarkedCorrectedBracketMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedCorrectedCylinderL2 (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    MemLp (asepFiniteRangeMarkedCorrectedCylinderMartingale D ρ p k V g t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=
  (asepFiniteRangeMarkedAxisRawMartingaleL2 D ρ hρ hρ1 p hp hpos k t).add (asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g t)

theorem asepFiniteRangeMarkedCorrectedCylinderSquareMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (t:NNReal):
    (∫a,(asepFiniteRangeMarkedCorrectedCylinderMartingale D ρ p k V g t a)^2 ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      (t:ℝ)*‖asepFiniteRangeRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2:=by
  have H:=asepFiniteRangeMarkedCorrectedTerminalVariance D hD ρ hρ hρ1 p hp hpos k t
    (asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg))
    (asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos V g t)
    (asepFiniteRangeMarkedCylinderL2ArrowNorm D hD ρ hρ hρ1 p hp hpos V g hg hR t)
    (asepFiniteRangeMarkedAxisCylinderL2ArrowInner D hD ρ hρ hρ1 p hp hpos k V g hg hR t)
  unfold asepFiniteRangeMarkedAxisRawMartingaleL2Vector asepFiniteRangeMarkedCylinderMartingaleL2Vector at H
  rw [←MemLp.toLp_add,actualPalmRealLpSquareIntegral] at H
  exact H

theorem asepFiniteRangeMarkedCorrectedBracketCoeffMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    (asepFiniteRangeMarkedCorrectedBracketCoeff D ρ p k V g ∅).re=
      ‖asepFiniteRangeRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let F:=asepFiniteRangeMarkedCorrectedCylinderMartingale D ρ p k V g
  let B:=asepFiniteRangeMarkedCorrectedCylinderBracket D ρ p k V g
  let C:=asepFiniteRangeMarkedCorrectedBracketObs D ρ p k V g
  have H:= (asepFiniteRangeMarkedCorrectedCylinderBracketMartingale D hD ρ hρ hρ1 p hp hpos k V g hg hR).2.2 0 1 (by norm_num) univ MeasurableSet.univ
  rw [Measure.restrict_univ] at H
  change (∫a,F 1 a^2-B 1 a ∂μ)=∫a,F 0 a^2-B 0 a ∂μ at H
  have hRaw:∀ᵐa∂μ,∀i:{z:Site // z∈D},asepFiniteRangeMarkedCompensatedCount D p i 0 a=0:=by
    rw [ae_all_iff]
    intro i
    filter_upwards [asepFiniteRangeMarkedCountInitialZeroAE D ρ hρ hρ1 p hp,asepFiniteRangeMarkedAdaptedCumulativeRateExactAllAE D ρ hρ hρ1 p hp i] with a h0 ha
    simp [asepFiniteRangeMarkedCompensatedCount,h0,ha 0,asepFiniteRangeMarkedIntegratedRate]
  have hzero:∀ᵐa∂μ,F 0 a^2-B 0 a=0:=by
    filter_upwards [hRaw,asepFiniteRangeMarkedCorrectedBracketObsIntegralAE D ρ hρ hρ1 p hp hpos k V g hg hR] with a ha hb
    unfold F B asepFiniteRangeMarkedCorrectedCylinderMartingale asepFiniteRangeMarkedAxisRawMartingale
    simp_rw [ha,mul_zero,Finset.sum_const_zero,zero_add]
    rw [hb 0]
    simp [asepFiniteRangeMarkedEnvMartingale,asepFiniteRangeMarkedAdaptedSupIntegral,asepFiniteRangeMarkedSupIntegrated]
  rw [integral_congr_ae hzero,integral_zero] at H
  have hF:=asepFiniteRangeMarkedCorrectedCylinderL2 D ρ hρ hρ1 p hp hpos k V g 1
  have hF2:Integrable (fun a=>F 1 a^2) μ:=(memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have hB:Integrable (B 1) μ:=by
    apply (asepFiniteRangeMarkedSupIntegratedIntegrable D μ C 0 1).congr
    filter_upwards [asepFiniteRangeMarkedCorrectedBracketObsIntegralAE D ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
    exact (ha 1).symm
  rw [integral_sub hF2 hB] at H
  have he:(∫a,B 1 a ∂μ)=(∫a,asepFiniteRangeMarkedSupIntegrated D C 0 1 a ∂μ):=by
    apply integral_congr_ae
    filter_upwards [asepFiniteRangeMarkedCorrectedBracketObsIntegralAE D ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
    exact ha 1
  have hMean:=asepFiniteRangeMarkedEnvCylinderIntegratedMean D hD ρ hρ hρ1 p hp hpos _ _ (asepFiniteRangeMarkedCorrectedBracketCoeffSupport D ρ p k V g) 0 1
  change (∫a,asepFiniteRangeMarkedSupIntegrated D C 0 1 a ∂μ)=_ at hMean
  simp only [NNReal.coe_one,one_mul] at hMean
  have hVar:=asepFiniteRangeMarkedCorrectedCylinderSquareMean D hD ρ hρ hρ1 p hp hpos k V g hg hR 1
  change (∫a,F 1 a^2 ∂μ)=_ at hVar
  simp only [NNReal.coe_one,one_mul] at hVar
  exact hMean.symm.trans (he.symm.trans ((sub_eq_zero.mp H).symm.trans hVar))

#print axioms asepFiniteRangeMarkedCorrectedCylinderL2
#print axioms asepFiniteRangeMarkedCorrectedCylinderSquareMean
#print axioms asepFiniteRangeMarkedCorrectedBracketCoeffMean
end
end ASEPTwoPin
