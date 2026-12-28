import ASEPActualPinHalfShiftPairing
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

def lowHalfShiftBound (m:ℕ) (δ:ℝ) (g:Finset Site→ℂ):ℝ≥0∞:=
  (m+1:ℕ)*ENNReal.ofReal (8320*δ*(Real.log (2+((m+1:ℕ):ℝ)/δ^2))^2)*
    ((36000*((m+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+1) g)
def unrestrictedHalfShiftBound (m:ℕ) (g:Finset Site→ℂ):ℝ≥0∞:=
  (m+1:ℕ)*ENNReal.ofReal (33280*(Real.log (2+((m+1:ℕ):ℝ)))^2)*
    ((36000*((m+1:ℕ):ℝ≥0∞))*complexExchangeEnergy (m+1) g)

theorem actualLowAnchoredShiftPairBound (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (j:Fin 2) (a b:Site)
    (g h:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hh:Summable fun B=>‖h B‖^2)
    (hEg:complexExchangeEnergy (m+1) g≠⊤) (hEh:complexExchangeEnergy (m+1) h≠⊤):
    let gLow:=actualPhysicalBallProjection (m+1) (by omega) δ g hg
    let u:=actualFreeTupleSeq m (pinSlice a gLow) (pinSlice_l2 gLow a (actualPhysicalBallL2 (m+1) (by omega) δ g hg))
    let v:=actualFreeTupleSeq m (pinSlice b h) (pinSlice_l2 h b hh)
    ENNReal.ofReal (‖inner ℂ v (freeTupleShift (freeDiagonalIndex (n:=m) (Pi.single j 1)) u-u)‖^2)≤
      4*lowHalfShiftBound m δ g*unrestrictedHalfShiftBound m h:=by
  intro gLow u v
  exact (actualDiagonalShiftPairingBound m j u v).trans
    (mul_le_mul' (mul_le_mul_left' (actualPinHalfShiftIntegral m δ hδ hδ1 j a g hg hEg) _) (actualPinHalfShiftUnrestrictedIntegral m j b h hh hEh))

theorem actualRightLowAnchoredShiftPairBound (m:ℕ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (j:Fin 2) (a b:Site)
    (g h:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2) (hh:Summable fun B=>‖h B‖^2)
    (hEg:complexExchangeEnergy (m+1) g≠⊤) (hEh:complexExchangeEnergy (m+1) h≠⊤):
    let hLow:=actualPhysicalBallProjection (m+1) (by omega) δ h hh
    let u:=actualFreeTupleSeq m (pinSlice a g) (pinSlice_l2 g a hg)
    let v:=actualFreeTupleSeq m (pinSlice b hLow) (pinSlice_l2 hLow b (actualPhysicalBallL2 (m+1) (by omega) δ h hh))
    ENNReal.ofReal (‖inner ℂ v (freeTupleShift (freeDiagonalIndex (n:=m) (Pi.single j 1)) u-u)‖^2)≤
      4*unrestrictedHalfShiftBound m g*lowHalfShiftBound m δ h:=by
  intro hLow u v
  exact (actualDiagonalShiftPairingBound m j u v).trans
    (mul_le_mul' (mul_le_mul_left' (actualPinHalfShiftUnrestrictedIntegral m j a g hg hEg) _) (actualPinHalfShiftIntegral m δ hδ hδ1 j b h hh hEh))

#print axioms actualLowAnchoredShiftPairBound
#print axioms actualRightLowAnchoredShiftPairBound
end
end ASEPTwoPin
