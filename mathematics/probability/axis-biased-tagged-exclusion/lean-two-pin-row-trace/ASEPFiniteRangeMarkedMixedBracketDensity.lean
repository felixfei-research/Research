import ASEPFiniteRangeMarkedMixedRawEndpointHistory
import ASEPActualPalmMarkedMixedBracketDensity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedMixedBracketSupport (D:Finset Site) (i:{z:Site // z∈D}) (V:Finset Site):Finset Site:=asepFiniteRangeTagSupport V i.val

def asepFiniteRangeMarkedMixedBracketCoeff (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (i:{z:Site // z∈D}) (g:Finset Site→ℂ):Finset Site→ℂ:=
  fun B=>(p i:ℂ)*asepFiniteRangeTagMark ρ i.val g B

theorem asepFiniteRangeMarkedMixedBracketCoeffSupport (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆asepFiniteRangeMarkedMixedBracketSupport D i V→asepFiniteRangeMarkedMixedBracketCoeff D ρ p i g B=0:=by
  intro B hB
  unfold asepFiniteRangeMarkedMixedBracketCoeff
  rw [asepFiniteRangeTagMarkSupport ρ V i.val g hg B hB,mul_zero]

theorem asepFiniteRangeMarkedMixedBracketCoeffEval (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    let χ:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ χ V g
    actualCylinderEval ρ χ (asepFiniteRangeMarkedMixedBracketSupport D i V) (asepFiniteRangeMarkedMixedBracketCoeff D ρ p i g) η=
      (p i:ℂ)*(F (asepFiniteRangeArrowUpdate (i.val,none) η)-F η):=by
  dsimp only
  unfold asepFiniteRangeMarkedMixedBracketSupport asepFiniteRangeMarkedMixedBracketCoeff
  rw [actualCylinderEvalScale,asepFiniteRangeArrowTagUpdateIncrement,asepFiniteRangeTagMarkCylinderEval ρ hρ hρ1 V i.val g hg η]
  rfl

def asepFiniteRangeMarkedMixedBracketObs (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ):(asepFiniteRangeMarkedSupClosure D):=
  asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeMarkedMixedBracketSupport D i V) (asepFiniteRangeMarkedMixedBracketCoeff D ρ p i g)

theorem asepFiniteRangeMarkedMixedBracketObsEval (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (z:(ASEPFiniteRangeMarkedState D)):
    ((asepFiniteRangeMarkedMixedBracketObs D ρ p i V g).1 z).re=
      asepFiniteRangeTagGradientReal D (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) p i z.1:=by
  unfold asepFiniteRangeMarkedMixedBracketObs
  rw [asepFiniteRangeMarkedEnvCylinderEval,asepFiniteRangeMarkedMixedBracketCoeffEval D ρ hρ hρ1 p i V g hg]
  simp [asepFiniteRangeTagGradientReal,Complex.mul_re]

#print axioms asepFiniteRangeMarkedMixedBracketCoeffSupport
#print axioms asepFiniteRangeMarkedMixedBracketCoeffEval
#print axioms asepFiniteRangeMarkedMixedBracketObsEval
end
end ASEPTwoPin
