import ASEPActualPalmPureConveyorRowPairBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

def actualConveyorRaiseMixedPair (rev:Bool) (k:ℤ) (b:Site) (u v:Finset Site→ℂ):ℂ:=
  ∑' B,star (pinSlice b v (verticalShiftCloud k B))*actualOrientedConveyorDifference rev u B

theorem actualConveyorRaiseMixedPairBound (rev:Bool) (m:ℕ) (k:ℤ) (b:Site) (u v:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2)
    (hU:∀B,B.card≠m→u B=0) (hV:∀B,B.card≠m+1→v B=0):
    ENNReal.ofReal (‖actualConveyorRaiseMixedPair rev k b u v‖^2)≤
      ((m:ℝ≥0∞)*conveyorRowsEnergy m u)*
      (8*(m:ℝ≥0∞)*complexExchangeEnergy (m+1) v):=by
  let F:=actualOrientedConveyorDifference rev u
  let G:=actualPinnedShiftedRowTest m k b ({-1,0}:Finset ℤ) v
  have hF:=actualOrientedConveyorDifference_l2 rev _ hu
  have hG:=actualPinnedShiftedRowTestL2 m k b ({-1,0}:Finset ℤ) v hv
  have hFh:=actualOrientedConveyorDifference_card rev m _ hU
  have hPair:actualConveyorRaiseMixedPair rev k b u v=∑'B,star (G B)*F B:=by
    unfold actualConveyorRaiseMixedPair
    apply tsum_congr;intro B
    by_cases hc:B.card=m
    · by_cases hr:∃y∈B,y.2∈({-1,0}:Finset ℤ)
      · change star (pinSlice b v (verticalShiftCloud k B))*F B=star (G B)*F B
        unfold G actualPinnedShiftedRowTest
        rw [if_pos ⟨hc,hr⟩]
      · have H:F B=0:=by unfold F actualOrientedConveyorDifference;rw [actualOrientedConveyorOffRows rev B hr,sub_self]
        change _=star (G B)*F B
        change star (pinSlice b v (verticalShiftCloud k B))*F B=_
        rw [H,mul_zero,mul_zero]
    · change star (pinSlice b v (verticalShiftCloud k B))*F B=star (G B)*F B
      have H:F B=0:=hFh B hc
      rw [H,mul_zero,mul_zero]
  rw [hPair]
  have H:=ENNReal.ofReal_le_ofReal (actualCountableComplexPairCauchy F G hF hG).2
  rw [ENNReal.ofReal_mul (tsum_nonneg (fun _=>sq_nonneg _)),
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hG,
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hF] at H
  have hmass:(∑'B,ENNReal.ofReal (‖F B‖^2))=homogeneousSqMass m F:=by
    unfold homogeneousSqMass
    apply tsum_congr;intro B
    by_cases hb:B.card=m
    · simp [hb]
    · have H:F B=0:=hFh B hb
      simp [hb,H]
  rw [hmass,mul_comm] at H
  apply H.trans
  apply mul_le_mul'
  · exact actualOrientedConveyorRowsMass rev m _
  · have h:=actualPinnedShiftedRowTestMass m k b ({-1,0}:Finset ℤ) v hv hV
    change (∑' B,ENNReal.ofReal (‖G B‖^2))≤_
    norm_num at h ⊢
    exact h


theorem actualConveyorRaiseMixedPairLowInput (rev:Bool) (m:ℕ) (k:ℤ) (b:Site) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (u v:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2)
    (hV:∀B,B.card≠m+2→v B=0):
    let ul:=actualPhysicalBallProjection (m+1) (by omega) δ u hu
    ENNReal.ofReal (‖actualConveyorRaiseMixedPair rev k b ul v‖^2)≤
      (((m+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (2*(δ/Real.pi))*complexExchangeEnergy (m+1) u)*
      (8*((m+1:ℕ):ℝ≥0∞)*complexExchangeEnergy (m+2) v):=by
  intro ul
  let F:=actualOrientedConveyorDifference rev ul
  let G:=actualPinnedShiftedRowTest (m+1) k b ({-1,0}:Finset ℤ) v
  have hul:=actualPhysicalBallL2 (m+1) (by omega) δ u hu
  have hF:=actualOrientedConveyorDifference_l2 rev ul hul
  have hG:=actualPinnedShiftedRowTestL2 (m+1) k b ({-1,0}:Finset ℤ) v hv
  have hUL:=actualPhysicalBallProjection_homogeneous (m+1) (by omega) δ u hu
  have hFh:=actualOrientedConveyorDifference_card rev (m+1) ul hUL
  have hPair:actualConveyorRaiseMixedPair rev k b ul v=∑'B,star (G B)*F B:=by
    unfold actualConveyorRaiseMixedPair
    apply tsum_congr;intro B
    by_cases hc:B.card=m+1
    · by_cases hr:∃y∈B,y.2∈({-1,0}:Finset ℤ)
      · change star (pinSlice b v (verticalShiftCloud k B))*F B=star (G B)*F B
        unfold G actualPinnedShiftedRowTest
        rw [if_pos ⟨hc,hr⟩]
      · have H:F B=0:=by unfold F actualOrientedConveyorDifference;rw [actualOrientedConveyorOffRows rev B hr,sub_self]
        change _=star (G B)*F B
        change star (pinSlice b v (verticalShiftCloud k B))*F B=_
        rw [H,mul_zero,mul_zero]
    · change star (pinSlice b v (verticalShiftCloud k B))*F B=star (G B)*F B
      have H:F B=0:=hFh B hc
      rw [H,mul_zero,mul_zero]
  rw [hPair]
  have H:=ENNReal.ofReal_le_ofReal (actualCountableComplexPairCauchy F G hF hG).2
  rw [ENNReal.ofReal_mul (tsum_nonneg (fun _=>sq_nonneg _)),
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hG,
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hF] at H
  have hmass:(∑'B,ENNReal.ofReal (‖F B‖^2))=homogeneousSqMass (m+1) F:=by
    unfold homogeneousSqMass
    apply tsum_congr;intro B
    by_cases hb:B.card=m+1
    · simp [hb]
    · have H:F B=0:=hFh B hb
      simp [hb,H]
  rw [hmass,mul_comm] at H
  apply H.trans
  apply mul_le_mul'
  · exact actualOrientedConveyorLowInput rev (m+1) (by omega) δ hδ.le (by linarith [Real.two_le_pi]) u hu
  · have h:=actualPinnedShiftedRowTestMass (m+1) k b ({-1,0}:Finset ℤ) v hv hV
    change (∑' B,ENNReal.ofReal (‖G B‖^2))≤_
    norm_num at h ⊢
    exact h

#print axioms actualConveyorRaiseMixedPairBound
#print axioms actualConveyorRaiseMixedPairLowInput
end
end ASEPTwoPin
