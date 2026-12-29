import ASEPActualPalmConveyorRaiseLowChildSector
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

def actualPalmConveyorRaiseHighWeight (m:ℕ):ℝ≥0∞:=8*((m+1:ℕ):ℝ≥0∞)^2
def actualPalmConveyorRaiseLowParentWeight (m:ℕ) (δ:ℝ):ℝ≥0∞:=
  actualPalmConveyorRaiseHighWeight m*ENNReal.ofReal (2*(δ/Real.pi))

theorem actualPalmConveyorRaiseHigh (rev:Bool) (m:ℕ) (b:Site) (u v:GlobalCloudL2)
    (hU:∀B,B.card≠m+1→u B=0) (hV:∀B,B.card≠m+2→v B=0):
    ENNReal.ofReal (‖actualPalmConveyorRaisePair rev b u v‖^2)≤actualPalmConveyorRaiseHighWeight m*
      complexExchangeEnergy (m+1) u*complexExchangeEnergy (m+2) v:=by
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  cases rev
  · rw [actualPalmConveyorRaisePairForward]
    apply (actualConveyorRaiseMixedPairBound true (m+1) 1 b u v hu hv hU hV).trans
    apply (mul_le_mul_right' (mul_le_mul_left' (rows_le_global_energy (m+1) u) _) _).trans_eq
    unfold actualPalmConveyorRaiseHighWeight;ring
  · rw [actualPalmConveyorRaisePairReverse]
    let U:=actualConveyorRaiseTranslate u
    have hU':Summable fun B:Finset Site=>‖U B‖^2:=by simpa using (lp.memℓp U).summable (by norm_num)
    apply (actualConveyorRaiseMixedPairBound false (m+1) 0 b U v hU' hv (actualConveyorRaiseTranslateCard _ _ hU) hV).trans
    apply (mul_le_mul_right' (mul_le_mul_left' (rows_le_global_energy (m+1) U) _) _).trans_eq
    unfold U;rw [actualConveyorRaiseTranslateEnergy]
    unfold actualPalmConveyorRaiseHighWeight;ring

theorem actualPalmConveyorRaiseLowParent (rev:Bool) (m:ℕ) (b:Site) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (u v:GlobalCloudL2) (hV:∀B,B.card≠m+2→v B=0):
    ENNReal.ofReal (‖actualPalmConveyorRaisePair rev b (actualFixedBallLp (m+1) (by omega) δ u) v‖^2)≤
      actualPalmConveyorRaiseLowParentWeight m δ*complexExchangeEnergy (m+1) u*complexExchangeEnergy (m+2) v:=by
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  cases rev
  · rw [actualPalmConveyorRaisePairForward]
    apply (actualConveyorRaiseMixedPairLowInput true m 1 b δ hδ hδ1 u v hu hv hV).trans_eq
    unfold actualPalmConveyorRaiseLowParentWeight actualPalmConveyorRaiseHighWeight;ring
  · rw [actualPalmConveyorRaisePairReverse,actualConveyorRaiseTranslateBall]
    let U:=actualConveyorRaiseTranslate u
    have hU':Summable fun B:Finset Site=>‖U B‖^2:=by simpa using (lp.memℓp U).summable (by norm_num)
    apply (actualConveyorRaiseMixedPairLowInput false m 0 b δ hδ hδ1 U v hU' hv hV).trans_eq
    unfold U;rw [actualConveyorRaiseTranslateEnergy]
    unfold actualPalmConveyorRaiseLowParentWeight actualPalmConveyorRaiseHighWeight;ring

#print axioms actualPalmConveyorRaiseHigh
#print axioms actualPalmConveyorRaiseLowParent
end
end ASEPTwoPin
