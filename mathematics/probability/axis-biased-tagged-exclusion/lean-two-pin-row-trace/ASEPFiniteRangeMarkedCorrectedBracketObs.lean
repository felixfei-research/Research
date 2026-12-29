import ASEPFiniteRangeMarkedCorrectedCylinderBracketIntegral
import ASEPFiniteRangeMarkedCorrectedBracketCoeff
import ASEPActualPalmMarkedCorrectedBracketObs
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedCorrectedBracketObs (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ):(asepFiniteRangeMarkedSupClosure D):=
  asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeMarkedCorrectedBracketSupport D V) (asepFiniteRangeMarkedCorrectedBracketCoeff D ρ p k V g)

theorem asepFiniteRangeMarkedCorrectedBracketObsEval (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (z:(ASEPFiniteRangeMarkedState D)):
    ((asepFiniteRangeMarkedCorrectedBracketObs D ρ p k V g).1 z).re=
      asepFiniteRangeMarkedCorrectedCylinderDensity D ρ p k V g z.1:=by
  unfold asepFiniteRangeMarkedCorrectedBracketObs
  rw [asepFiniteRangeMarkedEnvCylinderEval,asepFiniteRangeMarkedCorrectedBracketCoeffEval D ρ hρ hρ1 p k V g hg hR,Complex.ofReal_re]

theorem asepFiniteRangeMarkedCorrectedBracketObsIntegralAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeMarkedCorrectedCylinderBracket D ρ p k V g t a=
        asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedCorrectedBracketObs D ρ p k V g) 0 t a:=by
  filter_upwards [asepFiniteRangeMarkedCorrectedCylinderBracketIntegralAE D ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
  intro t
  rw [ha t]
  unfold asepFiniteRangeMarkedSupIntegrated
  simp_rw [zero_add,asepFiniteRangeMarkedCorrectedBracketObsEval D ρ hρ hρ1 p k V g hg hR]
  rfl

#print axioms asepFiniteRangeMarkedCorrectedBracketObsEval
#print axioms asepFiniteRangeMarkedCorrectedBracketObsIntegralAE
end
end ASEPTwoPin
