import ASEPActualPalmVacancyCommutatorStrong
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1700000

def actualPalmDirection (j:TaggedShiftKind):Site:=
  match j with
  | .horizontalForward=>(1,0)
  | .horizontalReverse=>(-1,0)
  | .verticalForward=>(0,1)
  | .verticalReverse=>(0,-1)

def actualPalmSiteEquiv (j:TaggedShiftKind):Site≃Site:=
  match j with
  | .horizontalForward=>horizontalShiftEquiv 1
  | .horizontalReverse=>horizontalShiftEquiv (-1)
  | .verticalForward=>successorEquiv.trans tyEquiv
  | .verticalReverse=>tyEquiv.symm.trans successorEquiv.symm

theorem actualPalmSiteEquiv_exact (j:TaggedShiftKind) (a:Site):
    actualPalmSiteEquiv j a=actualPalmSqueezedSiteShift (actualPalmDirection j) a:=by
  cases j
  · exact (actualPalmSqueezedEastSite a).symm
  · exact (actualPalmSqueezedWestSite a).symm
  · exact (actualPalmSqueezedNorthSite a).symm
  · exact (actualPalmSqueezedSouthSite a).symm

theorem actualPalmTaggedDifferenceExact (j:TaggedShiftKind) (g:Finset Site→ℂ) (B:Finset Site):
    actualPalmTaggedDifference j g B=actualCloudPermutation (actualPalmSiteEquiv j) g B-g B:=by
  cases j
  · change actualDiagonalCloudDifference (Pi.single (0:Fin 2) 1) g B=_
    unfold actualDiagonalCloudDifference
    apply congrArg (fun z:ℂ=>z-g B)
    change actualDiagonalCloudTranslate (Pi.single (0:Fin 2) 1) g B = _
    rw [actualDiagonalCloudTranslatePermutation]
    unfold actualCloudPermutation actualPalmSiteEquiv jointSiteShiftEquiv horizontalShiftEquiv verticalShiftEquiv
    congr 1
    apply congrArg (fun e:Site↪Site=>B.map e)
    apply Function.Embedding.ext
    intro p
    rcases p with ⟨x,y⟩
    simp [horizontalShiftSite,verticalShiftSite]
  · change actualDiagonalCloudDifference (-(Pi.single (0:Fin 2) 1)) g B=_
    unfold actualDiagonalCloudDifference
    apply congrArg (fun z:ℂ=>z-g B)
    change actualDiagonalCloudTranslate (-(Pi.single (0:Fin 2) 1)) g B = _
    rw [actualDiagonalCloudTranslatePermutation]
    unfold actualCloudPermutation actualPalmSiteEquiv jointSiteShiftEquiv horizontalShiftEquiv verticalShiftEquiv
    congr 1
    apply congrArg (fun e:Site↪Site=>B.map e)
    apply Function.Embedding.ext
    intro p
    rcases p with ⟨x,y⟩
    simp [horizontalShiftSite,verticalShiftSite]
  · change g (predecessorCloud (tyInvCloud B))-g B=_
    unfold actualCloudPermutation actualPalmSiteEquiv predecessorCloud tyInvCloud
    rw [Finset.map_map]
    rfl
  · change g (tyCloud (successorCloud B))-g B=_
    unfold actualCloudPermutation actualPalmSiteEquiv successorCloud tyCloud
    rw [Finset.map_map]
    rfl

#print axioms actualPalmSiteEquiv_exact
#print axioms actualPalmTaggedDifferenceExact
end
end ASEPTwoPin
