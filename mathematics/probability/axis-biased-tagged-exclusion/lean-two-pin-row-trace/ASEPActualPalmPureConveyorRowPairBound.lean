import ASEPActualPalmPureConveyorFormRowEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000

theorem actualPureConveyorLpMass (rev:Bool) (n:ℕ) (u:GlobalCloudL2)
    (hU:∀ B,B.card≠n→u B=0):
    ENNReal.ofReal (‖actualPureConveyorLp rev u‖^2)≤(n:ℝ≥0∞)*conveyorRowsEnergy n u:=by
  rw [actualGlobalCloudL2_mass]
  simp_rw [actualPureConveyorLpVal]
  have h:=actualOrientedConveyorDifference_card rev n u hU
  have he:(∑'B,ENNReal.ofReal (‖actualOrientedConveyorDifference rev u B‖^2))=homogeneousSqMass n (actualOrientedConveyorDifference rev u):=by
    unfold homogeneousSqMass
    apply tsum_congr;intro B;split_ifs with hb
    · rfl
    · simp [h B hb]
  rw [he]
  exact actualOrientedConveyorRowsMass rev n u

def actualPureConveyorRowPairWeight (n:ℕ):ℝ≥0∞:=
  2*(3*(2*(n:ℝ≥0∞)^2+(4608:ℝ≥0∞)^2)+(n:ℝ≥0∞)^2)

theorem actualPureConveyorRowPairBound (rev:Bool) (n:ℕ) (u v:GlobalCloudL2)
    (hU:∀ B,B.card≠n→u B=0) (hV:∀B,B.card≠n→v B=0):
    ENNReal.ofReal (‖actualPureConveyorPair rev u v‖^2)≤
      actualPureConveyorRowPairWeight n*conveyorRowsEnergy n u*conveyorRowsEnergy n v:=by
  have H (u v:GlobalCloudL2) (hU:∀ B,B.card≠n→u B=0) (hV:∀B,B.card≠n→v B=0):
      ENNReal.ofReal (‖actualPureConveyorPair false u v‖^2)≤
        actualPureConveyorRowPairWeight n*conveyorRowsEnergy n u*conveyorRowsEnergy n v:=by
    have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
    have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
    let X:=actualPureConveyorSkewL2 u v
    let Y:=inner ℂ (actualPureConveyorLp false v) (actualPureConveyorLp false u)
    have hx:=actualPureConveyorSkewRowEnergy n u v hu hv hU hV
    have hy:ENNReal.ofReal (‖Y‖^2)≤((n:ℝ≥0∞)*conveyorRowsEnergy n v)*((n:ℝ≥0∞)*conveyorRowsEnergy n u):=by
      have hnorm:‖Y‖≤‖actualPureConveyorLp false v‖*‖actualPureConveyorLp false u‖:=norm_inner_le_norm _ _
      have hh:=ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg (actualPureConveyorLp false v)) (norm_nonneg (actualPureConveyorLp false u)))).2 hnorm)
      rw [mul_pow,ENNReal.ofReal_mul (sq_nonneg _)] at hh
      exact hh.trans (mul_le_mul' (actualPureConveyorLpMass false n v hV) (actualPureConveyorLpMass false n u hU))
    have hp:‖actualPureConveyorPair false u v‖≤‖X‖+‖Y‖:=by
      have he:2*actualPureConveyorPair false u v=X-Y:=actualPureConveyorPairDecompose u v
      have ht:=norm_sub_le X Y
      rw [←he,norm_mul] at ht
      norm_num at ht
      linarith [norm_nonneg (actualPureConveyorPair false u v)]
    have hh:‖actualPureConveyorPair false u v‖^2≤2*(‖X‖^2+‖Y‖^2):=
      ((sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hp).trans (by nlinarith [sq_nonneg (‖X‖-‖Y‖)])
    apply (ENNReal.ofReal_le_ofReal hh).trans
    rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    apply (mul_le_mul_left' (add_le_add hx hy) _).trans_eq
    unfold actualPureConveyorRowPairWeight
    ring
  cases rev
  · exact H u v hU hV
  · rw [actualPureConveyorPairReverseAdjoint,norm_star]
    exact (H v u hV hU).trans_eq (by ring)

#print axioms actualPureConveyorRowPairBound
end
end ASEPTwoPin
