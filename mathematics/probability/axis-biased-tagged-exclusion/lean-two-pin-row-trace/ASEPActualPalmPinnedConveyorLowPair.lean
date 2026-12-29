import ASEPActualPalmPinnedShiftedRowMass
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualMixedConveyorPinnedPair (rev:Bool) (k:ℤ) (a b:Site) (u v:Finset Site→ℂ):ℂ:=
  ∑' B,star (pinSlice b v (verticalShiftCloud k B))*actualOrientedConveyorDifference rev (pinSlice a u) B

theorem actualOrientedConveyorRowsMass (rev:Bool) (m:ℕ) (g:Finset Site→ℂ):
    homogeneousSqMass m (actualOrientedConveyorDifference rev g)≤
      (m:ℝ≥0∞)*conveyorRowsEnergy m g:=by
  cases rev
  · exact actualConveyorRowsShiftEnergy m g
  · change homogeneousSqMass m (actualReverseConveyorCloudDifference g)≤_
    rw [actualReverseConveyorMassEq]
    exact actualConveyorRowsShiftEnergy m g

theorem actualMixedConveyorPinnedPairBound (rev:Bool) (m:ℕ) (k:ℤ) (a b:Site) (u v:Finset Site→ℂ)
    (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2)
    (hU:∀B,B.card≠m+1→u B=0) (hV:∀B,B.card≠m+1→v B=0):
    ENNReal.ofReal (‖actualMixedConveyorPinnedPair rev k a b u v‖^2)≤
      ((m:ℝ≥0∞)*conveyorRowsEnergy m (pinSlice a u))*
      (8*(m:ℝ≥0∞)*complexExchangeEnergy (m+1) v):=by
  let F:=actualOrientedConveyorDifference rev (pinSlice a u)
  let G:=actualPinnedShiftedRowTest m k b ({-1,0}:Finset ℤ) v
  have hF:=actualOrientedConveyorDifference_l2 rev _ (pinSlice_l2 u a hu)
  have hG:=actualPinnedShiftedRowTestL2 m k b ({-1,0}:Finset ℤ) v hv
  have hFh:=actualOrientedConveyorDifference_card rev m _ (pinSlice_card m u a hU)
  have hPair:actualMixedConveyorPinnedPair rev k a b u v=∑'B,star (G B)*F B:=by
    unfold actualMixedConveyorPinnedPair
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

theorem actualMixedConveyorPinnedPairLowInput (rev:Bool) (m:ℕ) (k:ℤ) (a b:Site) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1)
    (u v:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2) (hv:Summable fun B=>‖v B‖^2)
    (hV:∀B,B.card≠m+2→v B=0) (heu:complexExchangeEnergy (m+2) u≠⊤):
    let ul:=actualPhysicalBallProjection (m+2) (by omega) δ u hu
    ENNReal.ofReal (‖actualMixedConveyorPinnedPair rev k a b ul v‖^2)≤
      (((m+1:ℕ):ℝ≥0∞)*(ENNReal.ofReal (2*(δ/Real.pi))*complexExchangeEnergy (m+2) u+
        16*actualPinnedLowIncidentBound m δ u))*
      (8*((m+1:ℕ):ℝ≥0∞)*complexExchangeEnergy (m+2) v):=by
  intro ul
  have hul:=actualPhysicalBallL2 (m+2) (by omega) δ u hu
  have hUL:=actualPhysicalBallProjection_homogeneous (m+2) (by omega) δ u hu
  apply (actualMixedConveyorPinnedPairBound rev (m+1) k a b ul v hul hv hUL hV).trans
  exact mul_le_mul_right' (mul_le_mul_left' (actualPinnedLowRowEnergy m δ hδ hδ1 u hu heu a) _) _

#print axioms actualMixedConveyorPinnedPairBound
#print axioms actualMixedConveyorPinnedPairLowInput
end
end ASEPTwoPin
