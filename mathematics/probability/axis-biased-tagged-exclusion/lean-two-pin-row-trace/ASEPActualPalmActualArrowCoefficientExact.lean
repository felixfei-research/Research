import ASEPActualPalmActualPhysicalArrowEnergyExact
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmArrowBulkL2Coefficient (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (i:Fin 4) (x:Site):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    let D:=actualPalmSupArrowDifference V F (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,some x)
    actualPalmSupClosureL2Map ρ hρ hρ1 D=
      actualPalmCylinderLp _ _ (actualPalmBulkSiteOperatorSupport ρ V (actualPalmDirection (actualNearestTagKind i)) x g hG):=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let z:=actualPalmDirection (actualNearestTagKind i)
  let W:=actualPalmBulkSiteCylinderSupport V z x
  let d:=actualPalmBulkSiteOperator ρ z x g
  let D:=actualPalmSupArrowDifference V (actualCylinderEval ρ s V g) (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,some x)
  have hD:D=actualPalmSupCylinderClosedVector ρ s W d:=by
    apply Subtype.ext;apply lp.ext
    funext η
    change actualCylinderEval ρ s V g (actualPalmArrowUpdate (i,some x) η)-actualCylinderEval ρ s V g η=actualCylinderEval ρ s W d η
    rw [actualPalmArrowBulkUpdateIncrement,actualPalmBulkSiteOperatorEval ρ hρ hρ1 V z x g hG]
  change actualPalmSupClosureL2Map ρ hρ hρ1 D=_
  rw [hD,actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 W d (actualPalmBulkSiteOperatorSupport ρ V z x g hG)]

theorem actualPalmTaggedMarkOperatorSupport (ρ:ℝ) (V:Finset Site) (j:TaggedShiftKind)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆actualTagMarkCylinderSupport V j→actualPalmTaggedMarkOperator ρ j g B=0:=
  actualVacancyCylinderSupport ρ (actualPalmTagSupport V j) (squeezeSite (actualPalmDirection j)) _ (actualPalmTagSupportExact V g hG j)

theorem actualPalmArrowTagL2Coefficient (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (i:Fin 4):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    let D:=actualPalmSupArrowDifference V F (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,none)
    actualPalmSupClosureL2Map ρ hρ hρ1 D=
      actualPalmCylinderLp _ _ (actualPalmTaggedMarkOperatorSupport ρ V (actualNearestTagKind i) g hG):=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let j:=actualNearestTagKind i
  let W:=actualTagMarkCylinderSupport V j
  let d:=actualPalmTaggedMarkOperator ρ j g
  let D:=actualPalmSupArrowDifference V (actualCylinderEval ρ s V g) (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,none)
  have hD:D=actualPalmSupCylinderClosedVector ρ s W d:=by
    apply Subtype.ext;apply lp.ext
    funext η
    change actualCylinderEval ρ s V g (actualPalmArrowUpdate (i,none) η)-actualCylinderEval ρ s V g η=actualCylinderEval ρ s W d η
    rw [actualPalmArrowTagUpdateIncrement,actualPalmTaggedMarkCylinderEval ρ hρ hρ1 V j g hG]
    rfl
  change actualPalmSupClosureL2Map ρ hρ hρ1 D=_
  rw [hD,actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 W d (actualPalmTaggedMarkOperatorSupport ρ V j g hG)]

#print axioms actualPalmArrowBulkL2Coefficient
#print axioms actualPalmArrowTagL2Coefficient
end
end ASEPTwoPin
