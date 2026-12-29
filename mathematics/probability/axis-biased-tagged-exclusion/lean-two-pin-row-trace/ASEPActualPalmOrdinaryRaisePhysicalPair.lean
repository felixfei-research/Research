import ASEPActualPalmOrdinaryRaiseLowParent
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem actualPalmOrdinaryAnchorNeighbor (j:Fin 2):
    (squeezeSite (actualPalmDirection (actualPalmAxisForward j))=(0,0)∨
     neighbor (squeezeSite (actualPalmDirection (actualPalmAxisForward j))) (0,0)) ∧
    (squeezeSite (-actualPalmDirection (actualPalmAxisForward j))=(0,0)∨
     neighbor (squeezeSite (-actualPalmDirection (actualPalmAxisForward j))) (0,0)):=by
  fin_cases j <;> norm_num [actualPalmAxisForward,actualPalmDirection,squeezeSite,neighbor]

theorem actualOrdinaryPinDeltaPairSame (a:Site) (p:Fin 2→ℤ) (u v:GlobalCloudL2):
    actualOrdinaryPinDeltaPair a a p u v=0:=by
  unfold actualOrdinaryPinDeltaPair actualCylinderCoefficientInner
  simp

theorem actualPalmAxisOrdinaryRaisePairExact (a:Site) (j:Fin 2) (u v:GlobalCloudL2):
    actualCylinderCoefficientInner v (actualPalmAxisAnchorOrdinaryDifference a j u)=
      actualOrdinaryPinDeltaPair (squeezeSite (actualPalmDirection (actualPalmAxisForward j))) a (Pi.single j 1) u v-
      actualOrdinaryPinDeltaPair (squeezeSite (-actualPalmDirection (actualPalmAxisForward j))) a (-(Pi.single j 1)) u v:=by
  let b:=squeezeSite (actualPalmDirection (actualPalmAxisForward j))
  let c:=squeezeSite (-actualPalmDirection (actualPalmAxisForward j))
  let p:Fin 2→ℤ:=Pi.single j (1:ℤ)
  let F:=fun B=>actualPinCreation b (actualDiagonalCloudDifference p u) B-actualPinCreation a (actualDiagonalCloudDifference p u) B
  let G:=fun B=>actualPinCreation c (actualDiagonalCloudDifference (-p) u) B-actualPinCreation a (actualDiagonalCloudDifference (-p) u) B
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  have hF:Summable fun B=>‖F B‖^2:=actualL2_sub _ _ (actualPinCreation_l2 b _ (actualDiagonalCloudDifference_l2 p _ hu)) (actualPinCreation_l2 a _ (actualDiagonalCloudDifference_l2 p _ hu))
  have hG:Summable fun B=>‖G B‖^2:=actualL2_sub _ _ (actualPinCreation_l2 c _ (actualDiagonalCloudDifference_l2 (-p) _ hu)) (actualPinCreation_l2 a _ (actualDiagonalCloudDifference_l2 (-p) _ hu))
  change actualCylinderCoefficientInner v (fun B=>F B-G B)=actualCylinderCoefficientInner v F-actualCylinderCoefficientInner v G
  unfold actualCylinderCoefficientInner
  simp_rw [mul_sub]
  exact (actualCountableComplexPairCauchy F v hF hv).1.tsum_sub (actualCountableComplexPairCauchy G v hG hv).1

#print axioms actualPalmOrdinaryAnchorNeighbor
#print axioms actualPalmAxisOrdinaryRaisePairExact
end
end ASEPTwoPin
