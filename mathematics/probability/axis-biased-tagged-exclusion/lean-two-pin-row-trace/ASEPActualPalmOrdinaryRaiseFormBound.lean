import ASEPActualPalmOrdinaryRaisePinDifference
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

def actualOrdinaryPinDeltaPair (a b:Site) (p:Fin 2→ℤ) (u v:GlobalCloudL2):ℂ:=
  actualCylinderCoefficientInner v (fun B=>actualPinCreation a (actualDiagonalCloudDifference p u) B-
    actualPinCreation b (actualDiagonalCloudDifference p u) B)

theorem actualOrdinaryPinDeltaPairExact (a b:Site) (p:Fin 2→ℤ) (u v:GlobalCloudL2):
    actualOrdinaryPinDeltaPair a b p u v=
      actualCylinderCoefficientInner (pinDifference a b v) (actualDiagonalCloudDifference p u):=by
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  exact actualPinCreationDifferencePair a b _ _ (actualDiagonalCloudDifference_l2 p u hu) hv

theorem actualOrdinaryUnitShiftMass (m:ℕ) (p:Fin 2→ℤ)
    (hp:∃j:Fin 2,p=Pi.single j 1∨p= -(Pi.single j 1)) (u:Finset Site→ℂ):
    homogeneousSqMass m (actualDiagonalCloudDifference p u)≤(m:ℝ≥0∞)*complexExchangeEnergy m u:=by
  obtain ⟨j,hj|hj⟩:=hp <;> subst p <;> fin_cases j
  · exact actualFullHorizontalShiftEnergy_neg m u
  · exact actualFullVerticalShiftEnergy_neg m u
  · exact actualFullHorizontalShiftEnergy m u
  · exact actualFullVerticalShiftEnergy m u

theorem actualOrdinaryPinDeltaPairMassBound (m:ℕ) (a b:Site) (p:Fin 2→ℤ) (u v:GlobalCloudL2)
    (hU:∀B,B.card≠m→u B=0) (hV:∀B,B.card≠m+1→v B=0):
    ENNReal.ofReal (‖actualOrdinaryPinDeltaPair a b p u v‖^2)≤
      homogeneousSqMass m (pinDifference a b v)*homogeneousSqMass m (actualDiagonalCloudDifference p u):=by
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  let U:=actualDiagonalCloudDifference p u
  let V:=pinDifference a b v
  have hUs:=actualDiagonalCloudDifference_l2 p u hu
  have hVs:=pinDifference_l2 a b v hv
  have hUc:∀B,B.card≠m→U B=0:=by
    intro B hB
    unfold U actualDiagonalCloudDifference
    rw [hU _ (by rwa [jointShiftCloud_card]),hU B hB,sub_zero]
  have hVc:∀B,B.card≠m→V B=0:=by
    intro B hB
    unfold V pinDifference
    rw [pinSlice_card m v a hV B hB,pinSlice_card m v b hV B hB,sub_zero]
  have hmass (f:Finset Site→ℂ) (hf:∀B,B.card≠m→f B=0):
      homogeneousSqMass m f=∑'B,ENNReal.ofReal (‖f B‖^2):=by
    unfold homogeneousSqMass
    apply tsum_congr;intro B;split_ifs with hB
    · rfl
    · simp [hf B hB]
  rw [actualOrdinaryPinDeltaPairExact]
  have hh:=ENNReal.ofReal_le_ofReal (actualCountableComplexPairCauchy U V hUs hVs).2
  rw [ENNReal.ofReal_mul (tsum_nonneg fun _=>sq_nonneg _),ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hVs,
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hUs] at hh
  exact hh.trans_eq (by rw [hmass V hVc,hmass U hUc])

theorem actualOrdinaryPinDeltaPairBound (m:ℕ) (a b:Site) (hab:neighbor a b) (p:Fin 2→ℤ)
    (hp:∃j:Fin 2,p=Pi.single j 1∨p= -(Pi.single j 1)) (u v:GlobalCloudL2)
    (hU:∀B,B.card≠m→u B=0) (hV:∀B,B.card≠m+1→v B=0):
    ENNReal.ofReal (‖actualOrdinaryPinDeltaPair a b p u v‖^2)≤
      ((2+96*(m:ℝ≥0∞))*complexExchangeEnergy (m+1) v)*((m:ℝ≥0∞)*complexExchangeEnergy m u):=by
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  exact (actualOrdinaryPinDeltaPairMassBound m a b p u v hU hV).trans
    (mul_le_mul' (actualNeighborPinDifferenceMass m a b hab v hv hV) (actualOrdinaryUnitShiftMass m p hp u))

#print axioms actualOrdinaryPinDeltaPairExact
#print axioms actualOrdinaryUnitShiftMass
#print axioms actualOrdinaryPinDeltaPairBound
end
end ASEPTwoPin
