import ASEPActualPalmHorizontalAnchorPhysicalLow
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualVerticalAnchorPreserveRemainder (ρ:ℝ) (u:Finset Site→ℂ) (B:Finset Site):ℂ:=
  actualPalmRemovedConnectorAnchor ρ .verticalForward u B-
    (1-(ρ:ℂ))*(actualCloudPermutation (actualPalmSiteEquiv .verticalForward) u B-
      actualCloudPermutation (actualPalmSiteEquiv .verticalForward).symm u B)

def actualVerticalAnchorConveyorDifference (rev:Bool) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  if rev then actualCloudPermutation (actualPalmSiteEquiv .verticalForward).symm g B-
    actualCloudPermutation tyEquiv.symm g B
  else actualCloudPermutation (actualPalmSiteEquiv .verticalForward) g B-
    actualCloudPermutation tyEquiv g B

theorem actualVerticalAnchorConveyorGeometry (g:Finset Site→ℂ) (B:Finset Site):
    actualVerticalAnchorConveyorDifference false g B=g (predecessorCloud (tyInvCloud B))-g (tyInvCloud B) ∧
    actualVerticalAnchorConveyorDifference true g B=g (tyCloud (successorCloud B))-g (tyCloud B):=by
  constructor <;> unfold actualVerticalAnchorConveyorDifference actualCloudPermutation actualPalmSiteEquiv
  · unfold predecessorCloud tyInvCloud
    simp only [Bool.false_eq_true,if_false,Finset.map_map]
    rfl
  · unfold successorCloud tyCloud
    simp only [if_true,Finset.map_map]
    rfl

theorem actualVerticalOrdinaryShiftExact (g:Finset Site→ℂ) (B:Finset Site):
    actualCloudPermutation tyEquiv g B=actualDiagonalCloudTranslate (Pi.single (1:Fin 2) 1) g B ∧
    actualCloudPermutation tyEquiv.symm g B=actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) 1)) g B:=by
  constructor <;> rw [actualDiagonalCloudTranslatePermutation] <;> congr 1 <;>
    apply Equiv.ext <;> intro x <;> rcases x with ⟨x,y⟩ <;>
    simp [jointSiteShiftEquiv,horizontalShiftEquiv,verticalShiftEquiv,horizontalShiftSite,verticalShiftSite,tyEquiv,ty,tyInv,sub_eq_add_neg]

theorem actualVerticalAnchorPreserveSplit (ρ:ℝ) (n:ℕ) (u:Finset Site→ℂ)
    (hu:∀B,B.card≠n→u B=0) (B:Finset Site) (hB:B.card=n):
    let a:=squeezeSite (-((0,1):Site))
    let b:=squeezeSite (0,1)
    let p:=Pi.single (1:Fin 2) (1:ℤ)
    actualVerticalAnchorPreserveRemainder ρ u B=
      (2*(ρ:ℂ)-1)*
      ((actualPinCreation b (actualDiagonalCloudDifference p (pinSlice a u)) B-
        actualPinCreation a (actualDiagonalCloudDifference (-p) (pinSlice b u)) B)+
       (actualPinCreation b (actualVerticalAnchorConveyorDifference false (pinSlice a u)) B-
        actualPinCreation a (actualVerticalAnchorConveyorDifference true (pinSlice b u)) B)):=by
  intro a b p
  unfold actualVerticalAnchorPreserveRemainder
  rw [actualPalmRemovedConnectorAnchorPreserve ρ .verticalForward n u hu B hB]
  have h1 (g:Finset Site→ℂ) (A:Finset Site):
    actualCloudPermutation (actualPalmSiteEquiv .verticalForward) g A-g A=
      actualDiagonalCloudDifference p g A+actualVerticalAnchorConveyorDifference false g A:=by
    unfold actualVerticalAnchorConveyorDifference actualDiagonalCloudDifference
    simp only [Bool.false_eq_true,if_false]
    change _=actualDiagonalCloudTranslate p g A-g A+_
    rw [←(actualVerticalOrdinaryShiftExact g A).1]
    ring
  have h2 (g:Finset Site→ℂ) (A:Finset Site):
    actualCloudPermutation (actualPalmSiteEquiv .verticalForward).symm g A-g A=
      actualDiagonalCloudDifference (-p) g A+actualVerticalAnchorConveyorDifference true g A:=by
    unfold actualVerticalAnchorConveyorDifference actualDiagonalCloudDifference
    simp only [if_true]
    change _=actualDiagonalCloudTranslate (-p) g A-g A+_
    rw [←(actualVerticalOrdinaryShiftExact g A).2]
    ring
  have hadd (c:Site) (g h:Finset Site→ℂ):
      actualPinCreation c (fun A=>g A+h A) B=actualPinCreation c g B+actualPinCreation c h B:=by
    unfold actualPinCreation;split_ifs <;> simp
  change (1-(ρ:ℂ))*_+(2*(ρ:ℂ)-1)*
      (actualPinCreation b (fun A=>actualCloudPermutation (actualPalmSiteEquiv .verticalForward) (pinSlice a u) A-pinSlice a u A) B-
       actualPinCreation a (fun A=>actualCloudPermutation (actualPalmSiteEquiv .verticalForward).symm (pinSlice b u) A-pinSlice b u A) B)-
      (1-(ρ:ℂ))*_ = _
  simp_rw [h1,h2,hadd]
  ring

#print axioms actualVerticalAnchorConveyorGeometry
#print axioms actualVerticalAnchorPreserveSplit
end
end ASEPTwoPin
