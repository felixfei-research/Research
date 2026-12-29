import ASEPActualPalmOrdinaryRaiseFormBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000
local instance : Fact (0<(1:ℝ)) := ⟨by norm_num⟩
local instance (priority := 10000) : MeasureSpace UnitAddCircle:=instMeasureSpaceUnitAddCircle
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=by
  change IsProbabilityMeasure (AddCircle.haarAddCircle:Measure UnitAddCircle);infer_instance

theorem actualOrdinaryPinDeltaPairLowChild (m:ℕ) (a b:Site) (hab:neighbor a b) (p:Fin 2→ℤ)
    (hp:∃j:Fin 2,p=Pi.single j 1∨p= -(Pi.single j 1)) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (u v:GlobalCloudL2) (hU:∀B,B.card≠m+1→u B=0) (hE:complexExchangeEnergy (m+2) v≠⊤):
    ENNReal.ofReal (‖actualOrdinaryPinDeltaPair a b p u (actualFixedBallLp (m+2) (by omega) δ v)‖^2)≤
      (2*(ENNReal.ofReal (δ^2)*complexExchangeEnergy (m+2) v)+
       8*(actualPalmCutTraceLowWeight m δ*complexExchangeEnergy (m+2) v))*
      ((m+1:ℕ):ℝ≥0∞)*complexExchangeEnergy (m+1) u:=by
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  let V:=actualFixedBallLp (m+2) (by omega) δ v
  have hV:∀B,B.card≠m+2→V B=0:=actualFixedBallLpHomogeneous _ _ _ _
  have hM:=actualLowChildPinDifference m δ hδ hδ1 a b hab v hv hE
  change homogeneousSqMass (m+1) (pinDifference a b V)≤_ at hM
  apply (actualOrdinaryPinDeltaPairMassBound (m+1) a b p u V hU hV).trans
  have ha:volume (actualMomentumBall δ)≤ENNReal.ofReal (δ^2):=by
    apply (actualBall_area_bound δ hδ.le (by linarith [Real.two_le_pi])).trans
    rw [←ENNReal.ofReal_pow (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h:δ/Real.pi≤δ:=(div_le_iff₀ Real.pi_pos).2 (by nlinarith [Real.two_le_pi])
    exact (sq_le_sq₀ (by positivity) hδ.le).2 h
  apply (mul_le_mul' (hM.trans (add_le_add (mul_le_mul_left' (mul_le_mul_right' ha _) _) le_rfl)) (actualOrdinaryUnitShiftMass (m+1) p hp u)).trans
  unfold actualPalmCutTraceLowWeight
  ring_nf
  exact le_rfl

#print axioms actualOrdinaryPinDeltaPairLowChild
end
end ASEPTwoPin
