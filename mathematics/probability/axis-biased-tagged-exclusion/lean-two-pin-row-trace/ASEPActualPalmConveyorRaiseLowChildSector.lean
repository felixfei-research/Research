import ASEPActualPalmConveyorRaisePhysicalExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

def actualConveyorRaiseChildWeight (m:ℕ) (δ:ℝ):ℝ≥0∞:=
  actualPureConveyorRowPairWeight (m+1)*(ENNReal.ofReal (2*(δ/Real.pi))+16*actualPalmCutTraceLowWeight m δ)

theorem actualConveyorRaiseMixedPairZero (rev:Bool) (b:Site) (u v:GlobalCloudL2):
    actualConveyorRaiseMixedPair rev 0 b u v=actualPureConveyorPair rev u (actualPinSliceCLM b v):=by
  rw [actualPureConveyorPairTsum]
  unfold actualConveyorRaiseMixedPair
  simp only [verticalShiftCloud_zero]
  rfl

theorem actualConveyorRaiseMixedPairOne (rev:Bool) (b:Site) (u v:GlobalCloudL2):
    actualConveyorRaiseMixedPair rev 1 b u v=actualConveyorRaiseMixedPair rev 0 (tyEquiv.symm b) u (actualConveyorRaiseTranslate v):=by
  unfold actualConveyorRaiseMixedPair
  simp only [verticalShiftCloud_zero]
  apply tsum_congr;intro B
  have he:pinSlice (tyEquiv.symm b) (actualConveyorRaiseTranslate v) B=pinSlice b v (tyCloud B):=by
    unfold actualConveyorRaiseTranslate
    change pinSlice (tyEquiv.symm b) (actualCloudPermutation tyEquiv.symm v) B=_
    rw [actualPinPermutationCovariant,Equiv.symm_symm,Equiv.apply_symm_apply]
    rfl
  rw [he,actualTyCloudVerticalShift]

theorem actualConveyorRaiseMixedLowChildZero (rev:Bool) (m:ℕ) (b:Site) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (u v:GlobalCloudL2) (hU:∀B,B.card≠m+1→u B=0) (hEv:complexExchangeEnergy (m+2) v≠⊤):
    ENNReal.ofReal (‖actualConveyorRaiseMixedPair rev 0 b u (actualFixedBallLp (m+2) (by omega) δ v)‖^2)≤
      actualConveyorRaiseChildWeight m δ*complexExchangeEnergy (m+1) u*complexExchangeEnergy (m+2) v:=by
  let V:=actualFixedBallLp (m+2) (by omega) δ v
  let G:=actualPinSliceCLM b V
  have hV:∀B,B.card≠m+2→V B=0:=actualFixedBallLpHomogeneous _ _ _ _
  have hG:∀B,B.card≠m+1→G B=0:=pinSlice_card (m+1) V b hV
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  rw [actualConveyorRaiseMixedPairZero]
  apply (actualPureConveyorRowPairBound rev (m+1) u G hU hG).trans
  have hrow:=actualPinnedLowRowEnergy m δ hδ hδ1 v hv hEv b
  change conveyorRowsEnergy (m+1) G≤ENNReal.ofReal (2*(δ/Real.pi))*complexExchangeEnergy (m+2) v+16*actualPinnedLowIncidentBound m δ v at hrow
  apply (mul_le_mul' (mul_le_mul_left' (rows_le_global_energy (m+1) u) _) hrow).trans_eq
  unfold actualConveyorRaiseChildWeight actualPinnedLowIncidentBound actualPalmCutTraceLowWeight
  ring

theorem actualPalmConveyorRaiseLowChild (rev:Bool) (m:ℕ) (b:Site) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (u v:GlobalCloudL2) (hU:∀B,B.card≠m+1→u B=0) (hEv:complexExchangeEnergy (m+2) v≠⊤):
    ENNReal.ofReal (‖actualPalmConveyorRaisePair rev b u (actualFixedBallLp (m+2) (by omega) δ v)‖^2)≤
      actualConveyorRaiseChildWeight m δ*complexExchangeEnergy (m+1) u*complexExchangeEnergy (m+2) v:=by
  cases rev
  · rw [actualPalmConveyorRaisePairForward,actualConveyorRaiseMixedPairOne,actualConveyorRaiseTranslateBall]
    have h:=actualConveyorRaiseMixedLowChildZero true m (tyEquiv.symm b) δ hδ hδ1 u (actualConveyorRaiseTranslate v) hU (by rwa [actualConveyorRaiseTranslateEnergy])
    rwa [actualConveyorRaiseTranslateEnergy] at h
  · rw [actualPalmConveyorRaisePairReverse]
    have h:=actualConveyorRaiseMixedLowChildZero false m b δ hδ hδ1 (actualConveyorRaiseTranslate u) v (actualConveyorRaiseTranslateCard _ _ hU) hEv
    rwa [actualConveyorRaiseTranslateEnergy] at h

#print axioms actualPalmConveyorRaiseLowChild
end
end ASEPTwoPin
