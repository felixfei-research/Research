import ASEPActualPalmCylinderPureSkew
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPalmRemovedConnectorAnchor (ρ:ℝ) (j:TaggedShiftKind) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  actualPalmTagPureSkew ρ j g B-
    actualPureSkewConnector ρ (squeezeSite (-actualPalmDirection j)) (squeezeSite (actualPalmDirection j)) g B

theorem actualPalmPinEndpointsDistinct (j:TaggedShiftKind):
    squeezeSite (-actualPalmDirection j)≠squeezeSite (actualPalmDirection j):=by
  intro h
  have hz:=actualPalmDirection_nonzero j
  have hh:=congrArg unSqueezeSite h
  rw [unSqueeze_squeeze _ (neg_ne_zero.mpr hz),unSqueeze_squeeze _ hz] at hh
  cases j <;> simp [actualPalmDirection] at hh

theorem actualPalmRemovedConnectorAnchorRaise (ρ:ℝ) (j:TaggedShiftKind) (n:ℕ)
    (g:Finset Site→ℂ) (hg:∀B,B.card≠n→g B=0) (B:Finset Site) (hB:B.card=n+1):
    actualPalmRemovedConnectorAnchor ρ j g B=
    -(Real.sqrt (ρ*(1-ρ)):ℂ)*
      (actualPinCreation (squeezeSite (actualPalmDirection j)) (actualPalmTaggedDifference j g) B-
       actualPinCreation (squeezeSite (-actualPalmDirection j)) (actualPalmTaggedDifference (actualPalmReverseTagKind j) g) B)-
     2*(Real.sqrt (ρ*(1-ρ)):ℂ)*
       (actualPinCreation (squeezeSite (actualPalmDirection j)) (actualPinNumberCoeff (squeezeSite (-actualPalmDirection j)) g) B-
        actualPinCreation (squeezeSite (-actualPalmDirection j)) (actualPinNumberCoeff (squeezeSite (actualPalmDirection j)) g) B):=by
  let a:=squeezeSite (-actualPalmDirection j)
  let b:=squeezeSite (actualPalmDirection j)
  unfold actualPalmRemovedConnectorAnchor
  have ht:=actualPalmTagSkewSplit ρ j g B
  change _=actualPalmTagPureSkew ρ j g B+(actualVacancyBlock ρ a g B-actualVacancyBlock ρ b g B) at ht
  rw [actualPalmTagSkewRaisingExact ρ j n g hg B hB,actualVacancyHomogeneousRaise ρ a n g hg B hB,
    actualVacancyHomogeneousRaise ρ b n g hg B hB] at ht
  rw [actualPureSkewConnectorHomogeneousRaise ρ a b (actualPalmPinEndpointsDistinct j) n g hg B hB]
  linear_combination -ht

#print axioms actualPalmRemovedConnectorAnchorRaise
end
end ASEPTwoPin
