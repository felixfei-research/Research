import ASEPActualPalmCommonPinMergedSpatial
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualPalmAxisForward (j:Fin 2):TaggedShiftKind:=if j=0 then .horizontalForward else .verticalForward

def actualPalmAxisAnchorOrdinaryRaise (j:Fin 2) (u:Finset Site→ℂ) (B:Finset Site):ℂ:=
  actualPinCreation (squeezeSite (actualPalmDirection (actualPalmAxisForward j))) (actualDiagonalCloudDifference (Pi.single j 1) u) B-
    actualPinCreation (squeezeSite (-actualPalmDirection (actualPalmAxisForward j))) (actualDiagonalCloudDifference (-(Pi.single j 1)) u) B

def actualPalmAxisAnchorOrdinaryDifference (a:Site) (j:Fin 2) (u:Finset Site→ℂ) (B:Finset Site):ℂ:=
  (actualPinCreation (squeezeSite (actualPalmDirection (actualPalmAxisForward j))) (actualDiagonalCloudDifference (Pi.single j 1) u) B-
    actualPinCreation a (actualDiagonalCloudDifference (Pi.single j 1) u) B)-
  (actualPinCreation (squeezeSite (-actualPalmDirection (actualPalmAxisForward j))) (actualDiagonalCloudDifference (-(Pi.single j 1)) u) B-
    actualPinCreation a (actualDiagonalCloudDifference (-(Pi.single j 1)) u) B)

theorem actualPalmMergedOrdinaryDriftCloud_val (ρ:ℝ) (v:Fin 2→ℝ) (u:GlobalCloudL2) (B:Finset Site):
    actualPalmMergedOrdinaryDriftCloud ρ v u B=
      ∑j:Fin 2,((ρ*v j/2:ℝ):ℂ)*(actualDiagonalCloudDifference (Pi.single j 1) u B-actualDiagonalCloudDifference (-(Pi.single j 1)) u B):=by
  have H (j:Fin 2):actualPalmOrdinaryAxisSkewCloud j u B=
      actualDiagonalCloudDifference (Pi.single j 1) u B-actualDiagonalCloudDifference (-(Pi.single j 1)) u B:=by
    unfold actualPalmOrdinaryAxisSkewCloud
    rw [lp.coeFn_sub]
    change actualCloudPermutation (jointSiteShiftEquiv (Pi.single j 1)) u B-
      actualCloudPermutation (jointSiteShiftEquiv (-(Pi.single j 1))) u B=_
    simp only [actualDiagonalCloudDifference]
    change _= (actualDiagonalCloudTranslate (Pi.single j 1) u B-u B)-
      (actualDiagonalCloudTranslate (-(Pi.single j 1)) u B-u B)
    rw [actualDiagonalCloudTranslatePermutation,actualDiagonalCloudTranslatePermutation,actualJointSiteShiftSymmNeg,actualJointSiteShiftSymmNeg]
    ring
  unfold actualPalmMergedOrdinaryDriftCloud
  rw [Fin.sum_univ_two,Fin.sum_univ_two,lp.coeFn_add]
  change ((ρ*v 0/2:ℝ):ℂ)*actualPalmOrdinaryAxisSkewCloud 0 u B+((ρ*v 1/2:ℝ):ℂ)*actualPalmOrdinaryAxisSkewCloud 1 u B=_
  rw [H,H]

theorem actualPalmCommonOrdinaryRaiseSplit (ρ:ℝ) (v:Fin 2→ℝ) (a:Site) (u:GlobalCloudL2) (B:Finset Site):
    (ρ:ℂ)*(∑j:Fin 2,(v j:ℂ)*actualPalmAxisAnchorOrdinaryRaise j u B)=
      2*actualPinCreation a (actualPalmMergedOrdinaryDriftCloud ρ v u) B+
        (ρ:ℂ)*(∑j:Fin 2,(v j:ℂ)*actualPalmAxisAnchorOrdinaryDifference a j u B):=by
  by_cases ha:a∈B
  · have H:=actualPalmMergedOrdinaryDriftCloud_val ρ v u (B.erase a)
    unfold actualPalmAxisAnchorOrdinaryRaise actualPalmAxisAnchorOrdinaryDifference
    simp only [actualPinCreation,if_pos ha,Fin.sum_univ_two] at H ⊢
    rw [H]
    push_cast
    ring
  · unfold actualPalmAxisAnchorOrdinaryRaise actualPalmAxisAnchorOrdinaryDifference
    simp only [actualPinCreation,if_neg ha,Fin.sum_univ_two,sub_zero,mul_zero,zero_add]

theorem actualPalmAxisPhysicalDifferenceSplit (j:Fin 2) (u:Finset Site→ℂ) (B:Finset Site):
    actualPalmTaggedDifference (actualPalmAxisForward j) u B=
      actualDiagonalCloudDifference (Pi.single j 1) u B+
        (if j=1 then actualVerticalAnchorConveyorDifference false u B else 0) ∧
    actualPalmTaggedDifference (actualPalmReverseTagKind (actualPalmAxisForward j)) u B=
      actualDiagonalCloudDifference (-(Pi.single j 1)) u B+
        (if j=1 then actualVerticalAnchorConveyorDifference true u B else 0):=by
  fin_cases j
  · change actualPalmTaggedDifference .horizontalForward u B=actualDiagonalCloudDifference (Pi.single (0:Fin 2) 1) u B+0 ∧
      actualPalmTaggedDifference .horizontalReverse u B=actualDiagonalCloudDifference (-(Pi.single (0:Fin 2) 1)) u B+0
    rw [add_zero,add_zero]
    exact ⟨rfl,rfl⟩
  · change actualPalmTaggedDifference .verticalForward u B=actualDiagonalCloudDifference (Pi.single (1:Fin 2) 1) u B+
      actualVerticalAnchorConveyorDifference false u B ∧
      actualPalmTaggedDifference .verticalReverse u B=actualDiagonalCloudDifference (-(Pi.single (1:Fin 2) 1)) u B+
      actualVerticalAnchorConveyorDifference true u B
    constructor
    · rw [actualPalmTaggedDifferenceExact]
      unfold actualVerticalAnchorConveyorDifference
      simp only [Bool.false_eq_true,if_false]
      rw [(actualVerticalOrdinaryShiftExact u B).1]
      unfold actualDiagonalCloudDifference actualDiagonalCloudTranslate
      ring
    · rw [actualPalmTaggedDifferenceExact]
      unfold actualVerticalAnchorConveyorDifference
      simp only [if_true]
      have he:actualPalmSiteEquiv .verticalReverse=(actualPalmSiteEquiv .verticalForward).symm:=actualPalmReverseTagEquiv .verticalForward
      rw [he,(actualVerticalOrdinaryShiftExact u B).2]
      unfold actualDiagonalCloudDifference actualDiagonalCloudTranslate
      ring

#print axioms actualPalmCommonOrdinaryRaiseSplit
#print axioms actualPalmAxisPhysicalDifferenceSplit
end
end ASEPTwoPin
