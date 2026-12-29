import ASEPActualPalmBallisticBulkBothGlobalTest
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualAnchoredOrdinaryUnrestrictedPair (m:ℕ) (j:Fin 2) (a b:Site)
    (u v:GlobalCloudL2) (hU:∀B,B.card≠m+1→u B=0) (hV:∀B,B.card≠m+1→v B=0)
    (p:Fin 2→ℤ) (hp:p=Pi.single j 1∨p= -(Pi.single j 1)):
    ENNReal.ofReal (‖actualAnchoredOrdinaryPair p a b u v‖^2)≤4*unrestrictedHalfShiftBound m u*unrestrictedHalfShiftBound m v:=by
  let hu:=actualReferenceVecL2 u
  let hv:=actualReferenceVecL2 v
  let U:=actualFreeTupleSeq m (pinSlice a u) (pinSlice_l2 u a hu)
  let V:=actualFreeTupleSeq m (pinSlice b v) (pinSlice_l2 v b hv)
  have hF:=actualPinHalfShiftUnrestrictedIntegral m j a u hu (actualPalmReferenceEnergyFinite _ _)
  have hG:=actualPinHalfShiftUnrestrictedIntegral m j b v hv (actualPalmReferenceEnergyFinite _ _)
  unfold actualAnchoredOrdinaryPair
  rw [actualAnchoredOrdinaryShiftPairExact m p a b u v hu hv hU hV]
  rcases hp with rfl|rfl
  · exact (actualDiagonalShiftPairingBound m j U V).trans (mul_le_mul' (mul_le_mul_left' hF _) hG)
  · change ENNReal.ofReal (‖inner ℂ V (freeTupleShift (freeDiagonalIndex (n:=m) (-(Pi.single j 1))) U-U)‖^2)≤_
    rw [show freeDiagonalIndex (n:=m) (-(Pi.single j 1))= -(freeDiagonalIndex (n:=m) (Pi.single j 1)) by rfl,
      actualReverseShiftPairing,Complex.norm_conj]
    exact ((actualDiagonalShiftPairingBound m j V U).trans (mul_le_mul' (mul_le_mul_left' hG _) hF)).trans_eq (by unfold unrestrictedHalfShiftBound;ring)

theorem actualVerticalPinnedConveyorUnrestricted (rev:Bool) (m:ℕ) (a b:Site)
    (u v:GlobalCloudL2) (hU:∀B,B.card≠m+1→u B=0) (hV:∀B,B.card≠m+1→v B=0):
    ENNReal.ofReal (‖actualVerticalPinnedConveyorPair rev a b u v‖^2)≤
      8*(m:ℝ≥0∞)^2*(1+192*(m:ℝ≥0∞))*complexExchangeEnergy (m+1) u*complexExchangeEnergy (m+1) v:=by
  have H (a b:Site) (u v:GlobalCloudL2) (hU:∀B,B.card≠m+1→u B=0) (hV:∀B,B.card≠m+1→v B=0):
      ENNReal.ofReal (‖actualVerticalPinnedConveyorPair false a b u v‖^2)≤
       8*(m:ℝ≥0∞)^2*(1+192*(m:ℝ≥0∞))*complexExchangeEnergy (m+1) u*complexExchangeEnergy (m+1) v:=by
    rw [actualVerticalPinnedConveyorPairForward a b u v (actualReferenceVecL2 u) (actualReferenceVecL2 v)]
    apply (actualMixedConveyorPinnedPairBound true m 1 a b u v (actualReferenceVecL2 u) (actualReferenceVecL2 v) hU hV).trans
    have hR:conveyorRowsEnergy m (pinSlice a u)≤(1+192*(m:ℝ≥0∞))*complexExchangeEnergy (m+1) u:=
      (rows_le_global_energy _ _).trans (actualPinSliceEnergy m u a hU (actualReferenceVecL2 u))
    apply (mul_le_mul_right' (mul_le_mul_left' hR _) _).trans_eq
    ring
  cases rev
  · exact H a b u v hU hV
  · rw [←star_star (actualVerticalPinnedConveyorPair true a b u v),←actualVerticalPinnedConveyorPairAdjoint b a v u (actualReferenceVecL2 v) (actualReferenceVecL2 u),norm_star]
    exact (H b a v u hV hU).trans_eq (by ring)

#print axioms actualAnchoredOrdinaryUnrestrictedPair
#print axioms actualVerticalPinnedConveyorUnrestricted
end
end ASEPTwoPin
