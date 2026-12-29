import ASEPFiniteRangeMarkedCylinderStationaryMean
import ASEPActualPalmMarkedCylinderBracketMean
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedCylinderBracketMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (t:NNReal):
    (∫a,asepFiniteRangeMarkedCylinderBracket D ρ p V g t a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
    (t:ℝ)*‖asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  have H:= (asepFiniteRangeMarkedCylinderBracketSquareMartingale D hD ρ hρ hρ1 p hp hpos V g hg hR).2.2 0 t (zero_le _) univ MeasurableSet.univ
  rw [Measure.restrict_univ] at H
  have hzero:∀ᵐa∂μ,asepFiniteRangeMarkedCylinderSquareMinusBracket D ρ p V g 0 a=0:=by
    filter_upwards [asepFiniteRangeMarkedCylinderBracketExactAE D ρ hρ hρ1 p hp hpos V g] with a ha
    unfold asepFiniteRangeMarkedCylinderSquareMinusBracket
    rw [ha 0]
    simp [asepFiniteRangeMarkedEnvMartingale,asepFiniteRangeMarkedAdaptedSupIntegral,asepFiniteRangeMarkedSupIntegrated]
  rw [integral_congr_ae hzero,integral_zero] at H
  unfold asepFiniteRangeMarkedCylinderSquareMinusBracket at H
  rw [integral_sub (asepFiniteRangeMarkedEnvMartingaleSquareIntegrable D ρ hρ hρ1 p hp hpos V g t)
    (asepFiniteRangeMarkedCylinderBracketIntegrable D ρ hρ hρ1 p hp hpos V g t)] at H
  have he:=asepFiniteRangeMarkedEnvMartingaleArrowNormEnergy D hD ρ hρ hρ1 p hp hpos V g hg hR t
  exact (sub_eq_zero.mp H).symm.trans he

theorem asepFiniteRangeMarkedCylinderBracketCoeffMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    (asepFiniteRangeMarkedCylinderBracketCoeff D ρ p V g ∅).re=
      ‖asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2:=by
  have H:=asepFiniteRangeMarkedCylinderBracketMean D hD ρ hρ hρ1 p hp hpos V g hg hR 1
  simp only [NNReal.coe_one,one_mul] at H
  have hE:(∫a,asepFiniteRangeMarkedCylinderBracket D ρ p V g 1 a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
    (∫a,asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedCylinderBracketObs D ρ p V g) 0 1 a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
    apply integral_congr_ae
    filter_upwards [asepFiniteRangeMarkedCylinderBracketExactAE D ρ hρ hρ1 p hp hpos V g] with a ha
    exact ha 1
  rw [hE] at H
  unfold asepFiniteRangeMarkedCylinderBracketObs at H
  rw [asepFiniteRangeMarkedEnvCylinderIntegratedMean D hD ρ hρ hρ1 p hp hpos _ _ (asepFiniteRangeMarkedCylinderBracketCoeffSupport D ρ p V g),NNReal.coe_one,one_mul] at H
  exact H

#print axioms asepFiniteRangeMarkedCylinderBracketMean
#print axioms asepFiniteRangeMarkedCylinderBracketCoeffMean
end
end ASEPTwoPin
