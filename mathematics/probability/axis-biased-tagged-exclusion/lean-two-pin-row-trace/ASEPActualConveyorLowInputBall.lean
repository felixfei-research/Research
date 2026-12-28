import ASEPActualCutoffGlobalEnergyStrong
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem actualLowConveyorBallInput (n:ℕ) (hn:0<n) (δ:ℝ) (hδ0:0≤δ) (hδ:δ<Real.pi)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass n (actualConveyorCloudDifference (actualPhysicalBallProjection n hn δ g hg))≤
      (n:ℝ≥0∞)*ENNReal.ofReal (2*(δ/Real.pi))*complexExchangeEnergy n g:=by
  let G:=actualPhysicalBallProjection n hn δ g hg
  let hG:=actualPhysicalBallL2 n hn δ g hg
  have hproj:actualCloudMomentumProjection n hn δ G hG=G:=actualBallVerticalStripInclusion n hn δ g hg
  have hrow:=actualProjectedConveyorRowEnergy n hn δ hδ0 hδ G hG
  rw [hproj] at hrow
  apply (actualConveyorRowsShiftEnergy n G).trans
  apply (mul_le_mul_left' (hrow.trans (mul_le_mul_left' (actualPhysicalBallEnergyContraction n hn δ g hg) _)) _).trans_eq
  rw [mul_assoc]

theorem actualReverseConveyorMassEq (n:ℕ) (g:Finset Site→ℂ):
    homogeneousSqMass n (actualReverseConveyorCloudDifference g)=homogeneousSqMass n (actualConveyorCloudDifference g):=by
  unfold homogeneousSqMass
  rw [←actualConveyorCloudEquiv.tsum_eq (fun B=>if B.card=n then ENNReal.ofReal (‖actualReverseConveyorCloudDifference g B‖^2) else 0)]
  apply tsum_congr;intro B
  change (if (successorCloud B).card=n then ENNReal.ofReal (‖g (predecessorCloud (successorCloud B))-g (successorCloud B)‖^2) else 0)=_
  rw [show (successorCloud B).card=B.card by simp [successorCloud],predecessor_successor_cloud,norm_sub_rev]
  rfl

theorem actualLowReverseConveyorBallInput (n:ℕ) (hn:0<n) (δ:ℝ) (hδ0:0≤δ) (hδ:δ<Real.pi)
    (g:Finset Site→ℂ) (hg:Summable fun B=>‖g B‖^2):
    homogeneousSqMass n (actualReverseConveyorCloudDifference (actualPhysicalBallProjection n hn δ g hg))≤
      (n:ℝ≥0∞)*ENNReal.ofReal (2*(δ/Real.pi))*complexExchangeEnergy n g:=by
  rw [actualReverseConveyorMassEq]
  exact actualLowConveyorBallInput n hn δ hδ0 hδ g hg

#print axioms actualLowConveyorBallInput
#print axioms actualLowReverseConveyorBallInput
end
end ASEPTwoPin
