import ASEPActualPalmBallTranslationExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualVerticalPinnedConveyorPair (rev:Bool) (a b:Site) (u v:Finset Site→ℂ):ℂ:=
  actualCylinderCoefficientInner v (actualPinCreation b (actualVerticalAnchorConveyorDifference rev (pinSlice a u)))

theorem actualVerticalAnchorConveyorDifferenceL2 (rev:Bool) (g:Finset Site→ℂ)
    (hg:Summable fun B=>‖g B‖^2):
    Summable fun B=>‖actualVerticalAnchorConveyorDifference rev g B‖^2:=by
  cases rev <;> simp only [actualVerticalAnchorConveyorDifference,Bool.false_eq_true,if_false,if_true]
  · apply actualL2_sub
    · exact hg.comp_injective (actualCylinderCloudEquiv (actualPalmSiteEquiv .verticalForward).symm).injective
    · exact hg.comp_injective (actualCylinderCloudEquiv tyEquiv.symm).injective
  · apply actualL2_sub
    · exact hg.comp_injective (actualCylinderCloudEquiv (actualPalmSiteEquiv .verticalForward)).injective
    · exact hg.comp_injective (actualCylinderCloudEquiv tyEquiv).injective

theorem actualTyCloudVerticalShift (B:Finset Site):tyCloud B=verticalShiftCloud 1 B:=by rfl

theorem actualVerticalPinnedConveyorPairForward (a b:Site) (u v:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2):
    actualVerticalPinnedConveyorPair false a b u v=actualMixedConveyorPinnedPair true 1 a b u v:=by
  unfold actualVerticalPinnedConveyorPair
  rw [actualPinCreationCoefficientAdjoint b _ _ (actualVerticalAnchorConveyorDifferenceL2 false _ (pinSlice_l2 u a hu)) hv]
  unfold actualCylinderCoefficientInner actualMixedConveyorPinnedPair
  rw [←tyCloudEquiv.tsum_eq]
  apply tsum_congr;intro B
  change star (pinSlice b v (tyCloud B))*actualVerticalAnchorConveyorDifference false (pinSlice a u) (tyCloud B)=_
  rw [(actualVerticalAnchorConveyorGeometry (pinSlice a u) (tyCloud B)).1,tyInvCloud_tyCloud,actualTyCloudVerticalShift]
  rfl

theorem actualVerticalPinnedConveyorPairReverse (a b:Site) (u v:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2):
    actualVerticalPinnedConveyorPair true a b u v=
      actualMixedConveyorPinnedPair false 0 (tyEquiv.symm a) b (actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) 1)) u) v:=by
  unfold actualVerticalPinnedConveyorPair
  rw [actualPinCreationCoefficientAdjoint b _ _ (actualVerticalAnchorConveyorDifferenceL2 true _ (pinSlice_l2 u a hu)) hv]
  unfold actualCylinderCoefficientInner actualMixedConveyorPinnedPair
  apply tsum_congr;intro B
  rw [(actualVerticalAnchorConveyorGeometry (pinSlice a u) B).2]
  have he (A:Finset Site):pinSlice (tyEquiv.symm a) (actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) 1)) u) A=
      pinSlice a u (tyCloud A):=by
    have hp:actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) 1)) u=actualCloudPermutation tyEquiv.symm u:=
      funext (fun C=>(actualVerticalOrdinaryShiftExact u C).2.symm)
    rw [hp,actualPinPermutationCovariant,Equiv.symm_symm,Equiv.apply_symm_apply]
    rfl
  change _=star (pinSlice b v (verticalShiftCloud 0 B))*
    (pinSlice (tyEquiv.symm a) (actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) 1)) u) (successorCloud B)-
     pinSlice (tyEquiv.symm a) (actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) 1)) u) B)
  rw [he,he,verticalShiftCloud_zero]

#print axioms actualVerticalPinnedConveyorPairForward
#print axioms actualVerticalPinnedConveyorPairReverse
end
end ASEPTwoPin
