import ASEPActualPalmMarkedCylinderStationaryMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedCylinderBracketMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (t:NNReal):
    (∫a,actualPalmMarkedCylinderBracket ρ p V g t a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
    (t:ℝ)*‖actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  have H:= (actualPalmMarkedCylinderBracketSquareMartingale ρ hρ hρ1 p hp hpos V g hg hR).2.2 0 t (zero_le _) univ MeasurableSet.univ
  rw [Measure.restrict_univ] at H
  have hzero:∀ᵐa∂μ,actualPalmMarkedCylinderSquareMinusBracket ρ p V g 0 a=0:=by
    filter_upwards [actualPalmMarkedCylinderBracketExactAE ρ hρ hρ1 p hp hpos V g] with a ha
    unfold actualPalmMarkedCylinderSquareMinusBracket
    rw [ha 0]
    simp [actualPalmMarkedEnvMartingale,actualPalmMarkedAdaptedSupIntegral,actualPalmMarkedSupIntegrated]
  rw [integral_congr_ae hzero,integral_zero] at H
  unfold actualPalmMarkedCylinderSquareMinusBracket at H
  rw [integral_sub (actualPalmMarkedEnvMartingaleSquareIntegrable ρ hρ hρ1 p hp hpos V g t)
    (actualPalmMarkedCylinderBracketIntegrable ρ hρ hρ1 p hp hpos V g t)] at H
  have he:=actualPalmMarkedEnvMartingaleArrowNormEnergy ρ hρ hρ1 p hp hpos V g hg hR t
  exact (sub_eq_zero.mp H).symm.trans he

theorem actualPalmMarkedCylinderBracketCoeffMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    (actualPalmMarkedCylinderBracketCoeff ρ p V g ∅).re=
      ‖actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2:=by
  have H:=actualPalmMarkedCylinderBracketMean ρ hρ hρ1 p hp hpos V g hg hR 1
  simp only [NNReal.coe_one,one_mul] at H
  have hE:(∫a,actualPalmMarkedCylinderBracket ρ p V g 1 a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
    (∫a,actualPalmMarkedSupIntegrated (actualPalmMarkedCylinderBracketObs ρ p V g) 0 1 a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
    apply integral_congr_ae
    filter_upwards [actualPalmMarkedCylinderBracketExactAE ρ hρ hρ1 p hp hpos V g] with a ha
    exact ha 1
  rw [hE] at H
  unfold actualPalmMarkedCylinderBracketObs at H
  rw [actualPalmMarkedEnvCylinderIntegratedMean ρ hρ hρ1 p hp hpos _ _ (actualPalmMarkedCylinderBracketCoeffSupport ρ p V g),NNReal.coe_one,one_mul] at H
  exact H

#print axioms actualPalmMarkedCylinderBracketMean
#print axioms actualPalmMarkedCylinderBracketCoeffMean
end
end ASEPTwoPin
