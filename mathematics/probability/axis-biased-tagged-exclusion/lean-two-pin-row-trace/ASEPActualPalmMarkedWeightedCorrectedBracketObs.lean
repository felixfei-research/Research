import ASEPActualPalmMarkedWeightedCorrectedCylinderBracketIntegral
import ASEPActualPalmMarkedWeightedCorrectedBracketCoeff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedWeightedCorrectedBracketObs (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):actualPalmMarkedSupClosure:=
  actualPalmMarkedEnvCylinder ρ (actualPalmMarkedWeightedCorrectedBracketSupport V) (actualPalmMarkedWeightedCorrectedBracketCoeff ρ p k V g)

theorem actualPalmMarkedWeightedCorrectedBracketObsEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (z:ActualPalmMarkedState):
    ((actualPalmMarkedWeightedCorrectedBracketObs ρ p k V g).1 z).re=
      actualPalmMarkedWeightedCorrectedCylinderDensity ρ p k V g z.1:=by
  unfold actualPalmMarkedWeightedCorrectedBracketObs
  rw [actualPalmMarkedEnvCylinderEval,actualPalmMarkedWeightedCorrectedBracketCoeffEval ρ hρ hρ1 p k V g hg hR,Complex.ofReal_re]

theorem actualPalmMarkedWeightedCorrectedBracketObsIntegralAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmMarkedWeightedCorrectedCylinderBracket ρ p k V g t a=
        actualPalmMarkedSupIntegrated (actualPalmMarkedWeightedCorrectedBracketObs ρ p k V g) 0 t a:=by
  filter_upwards [actualPalmMarkedWeightedCorrectedCylinderBracketIntegralAE ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
  intro t
  rw [ha t]
  unfold actualPalmMarkedSupIntegrated
  simp_rw [zero_add,actualPalmMarkedWeightedCorrectedBracketObsEval ρ hρ hρ1 p k V g hg hR]
  rfl

#print axioms actualPalmMarkedWeightedCorrectedBracketObsEval
#print axioms actualPalmMarkedWeightedCorrectedBracketObsIntegralAE
end
end ASEPTwoPin
