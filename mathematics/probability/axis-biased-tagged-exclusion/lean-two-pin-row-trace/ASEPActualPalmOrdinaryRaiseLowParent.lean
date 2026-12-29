import ASEPActualPalmOrdinaryRaiseBallAdjoint
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem actualOrdinaryPinDeltaPairLowParentExact (m:ℕ) (hm:0<m) (a b:Site) (p:Fin 2→ℤ)
    (δ:ℝ) (u v:GlobalCloudL2):
    actualOrdinaryPinDeltaPair a b p (actualFixedBallLp m hm δ u) v=
      actualCylinderCoefficientInner
        (actualPhysicalBallProjection m hm δ (pinDifference a b v) (pinDifference_l2 a b v (by simpa using (lp.memℓp v).summable (by norm_num))))
        (actualDiagonalCloudDifference p u):=by
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  let U:=actualCloudPack (actualDiagonalCloudDifference p u) (actualDiagonalCloudDifference_l2 p u hu)
  let V:=actualCloudPack (pinDifference a b v) (pinDifference_l2 a b v hv)
  rw [actualOrdinaryPinDeltaPairExact,←actualOrdinaryBallDifferenceCommute m hm δ p u hu]
  change actualCylinderCoefficientInner V (actualFixedBallLp m hm δ U)=actualCylinderCoefficientInner (actualFixedBallLp m hm δ V) U
  simp_rw [actualOrdinaryBallLpCutoff m hm δ]
  exact actualPhysicalCutoffSelfAdjoint m hm _ _ _ V U

theorem actualOrdinaryPinDeltaPairLowParentBound (m:ℕ) (hm:0<m) (a b:Site) (hab:neighbor a b)
    (p:Fin 2→ℤ) (δ:ℝ) (hδ:0<δ) (hδ1:δ≤1) (u v:GlobalCloudL2)
    (hV:∀B,B.card≠m+1→v B=0):
    ENNReal.ofReal (‖actualOrdinaryPinDeltaPair a b p (actualFixedBallLp m hm δ u) v‖^2)≤
      ((2+96*(m:ℝ≥0∞)^2*ENNReal.ofReal (δ^2))*complexExchangeEnergy (m+1) v)*
        homogeneousSqMass m (actualDiagonalCloudDifference p (actualFixedBallLp m hm δ u)):=by
  have hu:Summable fun B:Finset Site=>‖u B‖^2:=by simpa using (lp.memℓp u).summable (by norm_num)
  have hv:Summable fun B:Finset Site=>‖v B‖^2:=by simpa using (lp.memℓp v).summable (by norm_num)
  let U:=actualDiagonalCloudDifference p (actualFixedBallLp m hm δ u)
  let V:=actualPhysicalBallProjection m hm δ (pinDifference a b v) (pinDifference_l2 a b v hv)
  have hUs:Summable fun B=>‖U B‖^2:=actualDiagonalCloudDifference_l2 p _ (by simpa using (lp.memℓp (actualFixedBallLp m hm δ u)).summable (by norm_num))
  have hVs:Summable fun B=>‖V B‖^2:=actualPhysicalBallL2 _ _ _ _ _
  have hUc:∀B,B.card≠m→U B=0:=by
    intro B hB
    unfold U actualDiagonalCloudDifference
    rw [actualFixedBallLpHomogeneous _ _ _ _ _ (by rwa [jointShiftCloud_card]),actualFixedBallLpHomogeneous _ _ _ _ _ hB,sub_zero]
  have hVc:∀B,B.card≠m→V B=0:=actualPhysicalBallProjection_homogeneous _ _ _ _ _
  have hmass (f:Finset Site→ℂ) (hf:∀B,B.card≠m→f B=0):
      homogeneousSqMass m f=∑'B,ENNReal.ofReal (‖f B‖^2):=by
    unfold homogeneousSqMass
    apply tsum_congr;intro B;split_ifs with hB
    · rfl
    · simp [hf B hB]
  let V0:=actualCloudPack (pinDifference a b v) (pinDifference_l2 a b v hv)
  let U0:=actualCloudPack (actualDiagonalCloudDifference p u) (actualDiagonalCloudDifference_l2 p u hu)
  have hEq:actualOrdinaryPinDeltaPair a b p (actualFixedBallLp m hm δ u) v=actualCylinderCoefficientInner V U:=by
    rw [actualOrdinaryPinDeltaPairLowParentExact]
    have hUeq:U=(fun B=>actualFixedBallLp m hm δ U0 B):= (actualOrdinaryBallDifferenceCommute m hm δ p u hu).symm
    rw [hUeq]
    change actualCylinderCoefficientInner (actualFixedBallLp m hm δ V0) U0=
      actualCylinderCoefficientInner (actualFixedBallLp m hm δ V0) (actualFixedBallLp m hm δ U0)
    have hId:actualFixedBallLp m hm δ (actualFixedBallLp m hm δ V0)=actualFixedBallLp m hm δ V0:=by
      apply lp.ext
      exact actualPhysicalBallIdempotent m hm δ V0 _
    conv_rhs=>rw [actualOrdinaryBallLpCutoff m hm δ U0,actualPhysicalCutoffSelfAdjoint,←actualOrdinaryBallLpCutoff,hId]
  rw [hEq]
  have hh:=ENNReal.ofReal_le_ofReal (actualCountableComplexPairCauchy U V hUs hVs).2
  rw [ENNReal.ofReal_mul (tsum_nonneg fun _=>sq_nonneg _),ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hVs,
    ENNReal.ofReal_tsum_of_nonneg (fun _=>sq_nonneg _) hUs,←hmass V hVc,←hmass U hUc] at hh
  exact hh.trans (mul_le_mul_right' (actualLowParentPinDifference m hm δ hδ hδ1 a b hab v hv hV) _)

#print axioms actualOrdinaryPinDeltaPairLowParentExact
#print axioms actualOrdinaryPinDeltaPairLowParentBound
end
end ASEPTwoPin
