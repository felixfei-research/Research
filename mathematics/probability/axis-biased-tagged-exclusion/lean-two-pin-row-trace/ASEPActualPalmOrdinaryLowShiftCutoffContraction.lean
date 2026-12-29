import ASEPActualPalmOrdinaryRaiseContinuous
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem actualOrdinaryCutoffShiftCommute (m:ℕ) (hm:0<m) (p:UnitTorus2→ℝ) (hp:Measurable p) (hb:∀z,0≤p z∧p z≤1)
    (k:Fin 2→ℤ) (u:GlobalCloudL2) (hu:Summable fun B=>‖u B‖^2):
    actualPhysicalBoundedMultiplier m hm p hp hb (actualDiagonalCloudDifference k u) (actualDiagonalCloudDifference_l2 k u hu)=
      actualDiagonalCloudDifference k (actualFixedCutoffLp m hm p hp hb u):=by
  have h:=actualDegreeBoundedCutoffDiagonalDifference m p hp hb k u hu
  unfold actualDegreeBoundedCutoff at h
  simp only [dif_pos hm] at h
  exact h

theorem actualOrdinaryLowShiftCutoffContraction (m:ℕ) (hm:0<m) (δ:ℝ) (p:UnitTorus2→ℝ) (hp:Measurable p)
    (hb:∀z,0≤p z∧p z≤1) (k:Fin 2→ℤ) (u:GlobalCloudL2):
    homogeneousSqMass m (actualDiagonalCloudDifference k (actualFixedBallLp m hm δ (actualFixedCutoffLp m hm p hp hb u)))≤
      homogeneousSqMass m (actualDiagonalCloudDifference k (actualFixedBallLp m hm δ u)):=by
  rw [actualFixedCutoffBallCommute]
  let U:=actualFixedBallLp m hm δ u
  have hU:Summable fun B=>‖U B‖^2:=by simpa using (lp.memℓp U).summable (by norm_num)
  rw [←actualOrdinaryCutoffShiftCommute m hm p hp hb k U hU]
  exact actualPhysicalBoundedMultiplierMass m hm p hp hb _ (actualDiagonalCloudDifference_l2 k U hU)

#print axioms actualOrdinaryLowShiftCutoffContraction
end
end ASEPTwoPin
