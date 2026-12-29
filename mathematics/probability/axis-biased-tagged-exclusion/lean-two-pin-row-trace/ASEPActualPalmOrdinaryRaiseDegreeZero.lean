import ASEPActualPalmOrdinaryRaisePhysicalGlobal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem actualOrdinaryDegreeZeroShift (k:Fin 2→ℤ) (u:GlobalCloudL2) (hU:∀B,B.card≠0→u B=0):
    actualDiagonalCloudDifference k u=0:=by
  funext B
  unfold actualDiagonalCloudDifference
  by_cases hB:B.card=0
  · have he:B=∅:=Finset.card_eq_zero.mp hB
    subst B
    simp [jointShiftCloud,horizontalShiftCloud,verticalShiftCloud]
  · rw [hU _ (by rwa [jointShiftCloud_card]),hU _ hB,sub_zero]
    rfl

theorem actualPalmAxisOrdinaryRaiseDegreeZero (a:Site) (j:Fin 2) (u:GlobalCloudL2)
    (hU:∀B,B.card≠0→u B=0):
    actualPalmAxisAnchorOrdinaryDifference a j u=0:=by
  unfold actualPalmAxisAnchorOrdinaryDifference
  simp_rw [actualOrdinaryDegreeZeroShift _ u hU]
  funext B
  simp [actualPinCreation]

#print axioms actualPalmAxisOrdinaryRaiseDegreeZero
end
end ASEPTwoPin
