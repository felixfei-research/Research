import ASEPActualPalmMarkedCorrectedBracketObs
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedCorrectedCylinderL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    MemLp (actualPalmMarkedCorrectedCylinderMartingale ρ p k V g t) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=
  (actualPalmMarkedAxisRawMartingaleL2 ρ hρ hρ1 p hp hpos k t).add (actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g t)

theorem actualPalmMarkedCorrectedCylinderSquareMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (t:NNReal):
    (∫a,(actualPalmMarkedCorrectedCylinderMartingale ρ p k V g t a)^2 ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
      (t:ℝ)*‖actualPalmRawTagArrowField ρ p k+actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2:=by
  have H:=actualPalmMarkedCorrectedTerminalVariance ρ hρ hρ1 p hp hpos k t
    (actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg))
    (actualPalmMarkedCylinderMartingaleL2Vector ρ hρ hρ1 p hp hpos V g t)
    (actualPalmMarkedCylinderL2ArrowNorm ρ hρ hρ1 p hp hpos V g hg hR t)
    (actualPalmMarkedAxisCylinderL2ArrowInner ρ hρ hρ1 p hp hpos k V g hg hR t)
  unfold actualPalmMarkedAxisRawMartingaleL2Vector actualPalmMarkedCylinderMartingaleL2Vector at H
  rw [←MemLp.toLp_add,actualPalmRealLpSquareIntegral] at H
  exact H

theorem actualPalmMarkedCorrectedBracketCoeffMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    (actualPalmMarkedCorrectedBracketCoeff ρ p k V g ∅).re=
      ‖actualPalmRawTagArrowField ρ p k+actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let F:=actualPalmMarkedCorrectedCylinderMartingale ρ p k V g
  let B:=actualPalmMarkedCorrectedCylinderBracket ρ p k V g
  let C:=actualPalmMarkedCorrectedBracketObs ρ p k V g
  have H:= (actualPalmMarkedCorrectedCylinderBracketMartingale ρ hρ hρ1 p hp hpos k V g hg hR).2.2 0 1 (by norm_num) univ MeasurableSet.univ
  rw [Measure.restrict_univ] at H
  change (∫a,F 1 a^2-B 1 a ∂μ)=∫a,F 0 a^2-B 0 a ∂μ at H
  have hRaw:∀ᵐa∂μ,∀i:Fin 4,actualPalmMarkedCompensatedCount p i 0 a=0:=by rw [ae_all_iff];exact fun i=>actualPalmMarkedRawMartingaleInitialZeroAE ρ hρ hρ1 p hp hpos i
  have hzero:∀ᵐa∂μ,F 0 a^2-B 0 a=0:=by
    filter_upwards [hRaw,actualPalmMarkedCorrectedBracketObsIntegralAE ρ hρ hρ1 p hp hpos k V g hg hR] with a ha hb
    unfold F B actualPalmMarkedCorrectedCylinderMartingale actualPalmMarkedAxisRawMartingale
    simp_rw [ha,mul_zero,Finset.sum_const_zero,zero_add]
    rw [hb 0]
    simp [actualPalmMarkedEnvMartingale,actualPalmMarkedAdaptedSupIntegral,actualPalmMarkedSupIntegrated]
  rw [integral_congr_ae hzero,integral_zero] at H
  have hF:=actualPalmMarkedCorrectedCylinderL2 ρ hρ hρ1 p hp hpos k V g 1
  have hF2:Integrable (fun a=>F 1 a^2) μ:=(memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have hB:Integrable (B 1) μ:=by
    apply (actualPalmMarkedSupIntegratedIntegrable μ C 0 1).congr
    filter_upwards [actualPalmMarkedCorrectedBracketObsIntegralAE ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
    exact (ha 1).symm
  rw [integral_sub hF2 hB] at H
  have he:(∫a,B 1 a ∂μ)=(∫a,actualPalmMarkedSupIntegrated C 0 1 a ∂μ):=by
    apply integral_congr_ae
    filter_upwards [actualPalmMarkedCorrectedBracketObsIntegralAE ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
    exact ha 1
  have hMean:=actualPalmMarkedEnvCylinderIntegratedMean ρ hρ hρ1 p hp hpos _ _ (actualPalmMarkedCorrectedBracketCoeffSupport ρ p k V g) 0 1
  change (∫a,actualPalmMarkedSupIntegrated C 0 1 a ∂μ)=_ at hMean
  simp only [NNReal.coe_one,one_mul] at hMean
  have hVar:=actualPalmMarkedCorrectedCylinderSquareMean ρ hρ hρ1 p hp hpos k V g hg hR 1
  change (∫a,F 1 a^2 ∂μ)=_ at hVar
  simp only [NNReal.coe_one,one_mul] at hVar
  exact hMean.symm.trans (he.symm.trans ((sub_eq_zero.mp H).symm.trans hVar))

#print axioms actualPalmMarkedCorrectedCylinderL2
#print axioms actualPalmMarkedCorrectedCylinderSquareMean
#print axioms actualPalmMarkedCorrectedBracketCoeffMean
end
end ASEPTwoPin
