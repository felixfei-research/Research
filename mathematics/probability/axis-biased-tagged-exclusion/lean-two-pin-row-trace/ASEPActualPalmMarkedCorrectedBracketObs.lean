import ASEPActualPalmMarkedCorrectedCylinderBracketIntegral
import ASEPActualPalmMarkedCorrectedBracketCoeff
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedCorrectedBracketObs (ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ):actualPalmMarkedSupClosure:=
  actualPalmMarkedEnvCylinder ρ (actualPalmMarkedCorrectedBracketSupport V) (actualPalmMarkedCorrectedBracketCoeff ρ p k V g)

theorem actualPalmMarkedCorrectedBracketObsEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (z:ActualPalmMarkedState):
    ((actualPalmMarkedCorrectedBracketObs ρ p k V g).1 z).re=
      actualPalmMarkedCorrectedCylinderDensity ρ p k V g z.1:=by
  unfold actualPalmMarkedCorrectedBracketObs
  rw [actualPalmMarkedEnvCylinderEval,actualPalmMarkedCorrectedBracketCoeffEval ρ hρ hρ1 p k V g hg hR,Complex.ofReal_re]

theorem actualPalmMarkedCorrectedBracketObsIntegralAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmMarkedCorrectedCylinderBracket ρ p k V g t a=
        actualPalmMarkedSupIntegrated (actualPalmMarkedCorrectedBracketObs ρ p k V g) 0 t a:=by
  filter_upwards [actualPalmMarkedCorrectedCylinderBracketIntegralAE ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
  intro t
  rw [ha t]
  unfold actualPalmMarkedSupIntegrated
  simp_rw [zero_add,actualPalmMarkedCorrectedBracketObsEval ρ hρ hρ1 p k V g hg hR]
  rfl

#print axioms actualPalmMarkedCorrectedBracketObsEval
#print axioms actualPalmMarkedCorrectedBracketObsIntegralAE
end
end ASEPTwoPin
