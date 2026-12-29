import ASEPActualPalmMarkedMixedRawEndpointHistory
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedMixedBracketSupport (i:Fin 4) (V:Finset Site):Finset Site:=actualTagMarkCylinderSupport V (actualNearestTagKind i)

def actualPalmMarkedMixedBracketCoeff (ρ:ℝ) (p:Fin 4→ℝ) (i:Fin 4) (g:Finset Site→ℂ):Finset Site→ℂ:=
  fun B=>(p i:ℂ)*actualPalmTaggedMarkOperator ρ (actualNearestTagKind i) g B

theorem actualPalmMarkedMixedBracketCoeffSupport (ρ:ℝ) (p:Fin 4→ℝ) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆actualPalmMarkedMixedBracketSupport i V→actualPalmMarkedMixedBracketCoeff ρ p i g B=0:=by
  intro B hB
  unfold actualPalmMarkedMixedBracketCoeff
  rw [actualPalmTaggedMarkOperatorSupport ρ V (actualNearestTagKind i) g hg B hB,mul_zero]

theorem actualPalmMarkedMixedBracketCoeffEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    let χ:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ χ V g
    actualCylinderEval ρ χ (actualPalmMarkedMixedBracketSupport i V) (actualPalmMarkedMixedBracketCoeff ρ p i g) η=
      (p i:ℂ)*(F (actualPalmArrowUpdate (i,none) η)-F η):=by
  dsimp only
  unfold actualPalmMarkedMixedBracketSupport actualPalmMarkedMixedBracketCoeff
  rw [actualCylinderEvalScale,actualPalmArrowTagUpdateIncrement,actualPalmTaggedMarkCylinderEval ρ hρ hρ1 V (actualNearestTagKind i) g hg η]
  rfl

def actualPalmMarkedMixedBracketObs (ρ:ℝ) (p:Fin 4→ℝ) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ):actualPalmMarkedSupClosure:=
  actualPalmMarkedEnvCylinder ρ (actualPalmMarkedMixedBracketSupport i V) (actualPalmMarkedMixedBracketCoeff ρ p i g)

theorem actualPalmMarkedMixedBracketObsEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (z:ActualPalmMarkedState):
    ((actualPalmMarkedMixedBracketObs ρ p i V g).1 z).re=
      actualPalmTagGradientReal (actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g) p i z.1:=by
  unfold actualPalmMarkedMixedBracketObs
  rw [actualPalmMarkedEnvCylinderEval,actualPalmMarkedMixedBracketCoeffEval ρ hρ hρ1 p i V g hg]
  simp [actualPalmTagGradientReal,Complex.mul_re]

#print axioms actualPalmMarkedMixedBracketCoeffSupport
#print axioms actualPalmMarkedMixedBracketCoeffEval
#print axioms actualPalmMarkedMixedBracketObsEval
end
end ASEPTwoPin
