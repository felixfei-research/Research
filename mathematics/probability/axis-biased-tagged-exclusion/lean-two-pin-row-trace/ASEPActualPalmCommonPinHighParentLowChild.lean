import ASEPActualPalmCommonPinHighHalfShift
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualCommonParentHighChildLowPair (n:ℕ) (hn:0<n) (ε δ:ℝ) (hε:0<ε) (hδ:0<δ) (hδ1:δ≤1)
    (j:Fin 2) (a:Site) (g h:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hh:Summable fun B=>‖h B‖^2)
    (hEg:complexExchangeEnergy n g≠⊤) (hEh:complexExchangeEnergy (n+1) h≠⊤):
    let G:=actualPhysicalHighProjection n hn ε g hg
    let H:=actualPhysicalBallProjection (n+1) (by omega) δ h hh
    let U:=actualFreeTupleSeq n G (actualPhysicalHighProjectionL2 n hn ε g hg)
    let V:=actualFreeTupleSeq n (pinSlice a H) (pinSlice_l2 H a (actualPhysicalBallL2 (n+1) (by omega) δ h hh))
    let C:=16*actualCommonParentHighHalfWeight n ε*complexExchangeEnergy n g*lowHalfShiftBound n δ h
    ENNReal.ofReal (‖inner ℂ V (freeTupleShift (freeDiagonalIndex (n:=n) (Pi.single j 1)) U-U)‖^2)≤C ∧
      ENNReal.ofReal (‖inner ℂ V (freeTupleShift (-(freeDiagonalIndex (n:=n) (Pi.single j 1))) U-U)‖^2)≤C:=by
  intro G H U V C
  have hU:=actualCommonParentHighHalfShift n hn ε hε j g hg hEg
  have hV:=actualPinHalfShiftIntegral n δ hδ hδ1 j a h hh hEh
  change (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (parentHalfShift j z*‖freeTupleSpectrum U z‖^2))≤_ at hU
  change (∫⁻ z:FreeTupleTorus n,ENNReal.ofReal (parentHalfShift j z*‖freeTupleSpectrum V z‖^2))≤lowHalfShiftBound n δ h at hV
  constructor
  · exact (actualDiagonalShiftPairingBound n j U V).trans (by
      unfold C
      calc
        _≤4*(4*actualCommonParentHighHalfWeight n ε*complexExchangeEnergy n g)*lowHalfShiftBound n δ h:=mul_le_mul' (mul_le_mul_left' hU _) hV
        _=_:=by ring)
  · rw [actualReverseShiftPairing,Complex.norm_conj]
    exact (actualDiagonalShiftPairingBound n j V U).trans (by
      unfold C
      calc
        _≤4*lowHalfShiftBound n δ h*(4*actualCommonParentHighHalfWeight n ε*complexExchangeEnergy n g):=mul_le_mul' (mul_le_mul_left' hV _) hU
        _=_:=by ring)

#print axioms actualCommonParentHighChildLowPair
end
end ASEPTwoPin
