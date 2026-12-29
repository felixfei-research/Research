import ASEPFiniteRangeFiniteBandDualToL2
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem asepFiniteRangeArrowBulkL2Coefficient (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (i:Site) (x:Site):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    let D:=asepFiniteRangeSupArrowDifference V F (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,some x)
    actualPalmSupClosureL2Map ρ hρ hρ1 D=
      actualPalmCylinderLp _ _ (actualPalmBulkSiteOperatorSupport ρ V i x g hG):=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let z:=i
  let W:=actualPalmBulkSiteCylinderSupport V z x
  let d:=actualPalmBulkSiteOperator ρ z x g
  let D:=asepFiniteRangeSupArrowDifference V (actualCylinderEval ρ s V g) (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,some x)
  have hD:D=actualPalmSupCylinderClosedVector ρ s W d:=by
    apply Subtype.ext;apply lp.ext
    funext η
    change actualCylinderEval ρ s V g (asepFiniteRangeArrowUpdate (i,some x) η)-actualCylinderEval ρ s V g η=actualCylinderEval ρ s W d η
    rw [asepFiniteRangeArrowBulkUpdateIncrement,actualPalmBulkSiteOperatorEval ρ hρ hρ1 V z x g hG]
  change actualPalmSupClosureL2Map ρ hρ hρ1 D=_
  rw [hD,actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 W d (actualPalmBulkSiteOperatorSupport ρ V z x g hG)]

theorem asepFiniteRangeArrowTagL2Coefficient (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (i:Site):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    let D:=asepFiniteRangeSupArrowDifference V F (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,none)
    actualPalmSupClosureL2Map ρ hρ hρ1 D=
      actualPalmCylinderLp _ _ (asepFiniteRangeTagMarkSupport ρ V i g hG):=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let j:=i
  let W:=asepFiniteRangeTagSupport V j
  let d:=asepFiniteRangeTagMark ρ j g
  let D:=asepFiniteRangeSupArrowDifference V (actualCylinderEval ρ s V g) (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,none)
  have hD:D=actualPalmSupCylinderClosedVector ρ s W d:=by
    apply Subtype.ext;apply lp.ext
    funext η
    change actualCylinderEval ρ s V g (asepFiniteRangeArrowUpdate (i,none) η)-actualCylinderEval ρ s V g η=actualCylinderEval ρ s W d η
    rw [asepFiniteRangeArrowTagUpdateIncrement,asepFiniteRangeTagMarkCylinderEval ρ hρ hρ1 V j g hG]
    rfl
  change actualPalmSupClosureL2Map ρ hρ hρ1 D=_
  rw [hD,actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 W d (asepFiniteRangeTagMarkSupport ρ V j g hG)]

#print axioms asepFiniteRangeArrowBulkL2Coefficient
#print axioms asepFiniteRangeArrowTagL2Coefficient
end
end ASEPTwoPin
