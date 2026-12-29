import ASEPFiniteRangeMarkedWeightedCorrectedCylinderBracketIntegral
import ASEPFiniteRangeMarkedWeightedCorrectedBracketCoeff
import ASEPActualPalmMarkedCorrectedBracketObs
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedWeightedCorrectedBracketObs (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ):(asepFiniteRangeMarkedSupClosure D):=
  asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeMarkedWeightedCorrectedBracketSupport D V) (asepFiniteRangeMarkedWeightedCorrectedBracketCoeff D ρ p k V g)

theorem asepFiniteRangeMarkedWeightedCorrectedBracketObsEval (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (z:(ASEPFiniteRangeMarkedState D)):
    ((asepFiniteRangeMarkedWeightedCorrectedBracketObs D ρ p k V g).1 z).re=
      asepFiniteRangeMarkedWeightedCorrectedCylinderDensity D ρ p k V g z.1:=by
  unfold asepFiniteRangeMarkedWeightedCorrectedBracketObs
  rw [asepFiniteRangeMarkedEnvCylinderEval,asepFiniteRangeMarkedWeightedCorrectedBracketCoeffEval D ρ hρ hρ1 p k V g hg hR,Complex.ofReal_re]

theorem asepFiniteRangeMarkedWeightedCorrectedBracketObsIntegralAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g t a=
        asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedWeightedCorrectedBracketObs D ρ p k V g) 0 t a:=by
  filter_upwards [asepFiniteRangeMarkedWeightedCorrectedCylinderBracketIntegralAE D ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
  intro t
  rw [ha t]
  unfold asepFiniteRangeMarkedSupIntegrated
  simp_rw [zero_add,asepFiniteRangeMarkedWeightedCorrectedBracketObsEval D ρ hρ hρ1 p k V g hg hR]
  rfl

#print axioms asepFiniteRangeMarkedWeightedCorrectedBracketObsEval
#print axioms asepFiniteRangeMarkedWeightedCorrectedBracketObsIntegralAE
end
end ASEPTwoPin
