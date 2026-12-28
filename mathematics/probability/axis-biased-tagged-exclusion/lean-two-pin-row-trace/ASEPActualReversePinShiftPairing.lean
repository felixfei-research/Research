import ASEPActualPinHalfShiftPhysicalPair
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualReverseShiftPairing (m:ℕ) (p:FreeTupleIndex m→ℤ) (u v:FreeTupleSequence m):
    inner ℂ v (freeTupleShift (-p) u-u)=(starRingEnd ℂ) (inner ℂ u (freeTupleShift p v-v)):=by
  let X:=freeTupleSpectrum u
  let Y:=freeTupleSpectrum v
  let A:=freeTupleSpectrum (freeTupleShift (-p) u-u)
  let B:=freeTupleSpectrum (freeTupleShift p v-v)
  have h1:inner ℂ v (freeTupleShift (-p) u-u)=inner ℂ Y A:=(LinearIsometryEquiv.inner_map_map mFourierBasis.repr.symm v _).symm
  have h2:inner ℂ u (freeTupleShift p v-v)=inner ℂ X B:=(LinearIsometryEquiv.inner_map_map mFourierBasis.repr.symm u _).symm
  rw [h1,h2,L2.inner_def,L2.inner_def,←integral_conj]
  apply integral_congr_ae
  filter_upwards [freeTupleDifferenceSpectrum (-p) u,freeTupleDifferenceSpectrum p v] with z hz1 hz2
  change A z=(mFourier (-p) z-1)*X z at hz1
  change B z=(mFourier p z-1)*Y z at hz2
  rw [RCLike.inner_apply,RCLike.inner_apply,hz1,hz2,mFourier_neg,map_mul,map_mul,map_sub,map_one,Complex.conj_conj]
  ring

theorem actualLowAnchoredReverseShiftPairBound (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (j:Fin 2) (a b:Site)
    (g h:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hh:Summable fun B=>‖h B‖^2)
    (hEg:complexExchangeEnergy (m+1) g≠⊤) (hEh:complexExchangeEnergy (m+1) h≠⊤):
    let gLow:=actualPhysicalBallProjection (m+1) (by omega) δ g hg
    let u:=actualFreeTupleSeq m (pinSlice a gLow) (pinSlice_l2 gLow a (actualPhysicalBallL2 (m+1) (by omega) δ g hg))
    let v:=actualFreeTupleSeq m (pinSlice b h) (pinSlice_l2 h b hh)
    ENNReal.ofReal (‖inner ℂ v (freeTupleShift (-(freeDiagonalIndex (n:=m) (Pi.single j 1))) u-u)‖^2)≤
      4*lowHalfShiftBound m δ g*unrestrictedHalfShiftBound m h:=by
  intro gLow u v
  rw [actualReverseShiftPairing,Complex.norm_conj]
  have hB:=actualRightLowAnchoredShiftPairBound m δ hδ hδ1 j b a h g hh hg hEh hEg
  convert hB using 1 <;> ac_rfl

theorem actualRightLowAnchoredReverseShiftPairBound (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (j:Fin 2) (a b:Site)
    (g h:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hh:Summable fun B=>‖h B‖^2)
    (hEg:complexExchangeEnergy (m+1) g≠⊤) (hEh:complexExchangeEnergy (m+1) h≠⊤):
    let hLow:=actualPhysicalBallProjection (m+1) (by omega) δ h hh
    let u:=actualFreeTupleSeq m (pinSlice a g) (pinSlice_l2 g a hg)
    let v:=actualFreeTupleSeq m (pinSlice b hLow) (pinSlice_l2 hLow b (actualPhysicalBallL2 (m+1) (by omega) δ h hh))
    ENNReal.ofReal (‖inner ℂ v (freeTupleShift (-(freeDiagonalIndex (n:=m) (Pi.single j 1))) u-u)‖^2)≤
      4*unrestrictedHalfShiftBound m g*lowHalfShiftBound m δ h:=by
  intro hLow u v
  rw [actualReverseShiftPairing,Complex.norm_conj]
  have hB:=actualLowAnchoredShiftPairBound m δ hδ hδ1 j b a h g hh hg hEh hEg
  convert hB using 1 <;> ac_rfl

#print axioms actualReverseShiftPairing
#print axioms actualLowAnchoredReverseShiftPairBound
#print axioms actualRightLowAnchoredReverseShiftPairBound
end
end ASEPTwoPin
