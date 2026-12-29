import ASEPActualPalmOrdinaryRaisePhysicalPair
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1200000

theorem actualOrdinaryLowMassSub (n:ℕ) (hn:0<n) (δ:ℝ) (f g:Finset Site→ℂ)
    (hf:Summable fun B=>‖f B‖^2) (hg:Summable fun B=>‖g B‖^2):
    actualDegreeLowMass n hn δ (fun B=>f B-g B) (actualL2_sub _ _ hf hg)≤
      2*(actualDegreeLowMass n hn δ f hf+actualDegreeLowMass n hn δ g hg):=by
  unfold actualDegreeLowMass
  rw [actualPhysicalBallProjection_sub n hn δ f g hf hg]
  exact homogeneousSqMass_sub _ _ _

theorem actualOrdinaryVerticalLowShiftMass (rev:Bool) (n:ℕ) (hn:0<n) (δ:ℝ) (hδ0:0≤δ) (hδ:δ<Real.pi)
    (u:Finset Site→ℂ) (hu:Summable fun B=>‖u B‖^2):
    let p:Fin 2→ℤ:=if rev then Pi.single 1 1 else -(Pi.single 1 1)
    let k:=if rev then TaggedShiftKind.verticalReverse else TaggedShiftKind.verticalForward
    actualDegreeLowMass n hn δ (actualDiagonalCloudDifference p u) (actualDiagonalCloudDifference_l2 p u hu)≤
      2*(actualDegreeLowMass n hn δ (actualTaggedDifference k u) (actualTaggedDifference_l2 k u hu)+
        ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi))*(n:ℝ≥0∞)*complexExchangeEnergy n u):=by
  cases rev
  · let p:Fin 2→ℤ:= -(Pi.single 1 1)
    let A:=actualDiagonalCloudTranslate p (actualConveyorCloudDifference u)
    let V:=actualTaggedDifference .verticalForward u
    let hA:=actualDiagonalCloudTranslate_l2 p _ (actualConveyorCloudDifference_l2 u hu)
    let hV:=actualTaggedDifference_l2 .verticalForward u hu
    have he:actualDiagonalCloudDifference p u=(fun X=>V X-A X):=by
      funext X
      unfold A V actualTaggedDifference actualForwardTaggedDifference actualForwardTaggedShift actualDiagonalCloudTranslate actualDiagonalCloudDifference actualConveyorCloudDifference p
      have hp:jointIndex 0 1=Pi.single (1:Fin 2) (1:ℤ):=by funext i;fin_cases i <;> simp [jointIndex]
      rw [neg_neg,←hp,←tyCloud_joint]
      ring
    change actualDegreeLowMass n hn δ (actualDiagonalCloudDifference p u) _≤_
    rw [show actualDegreeLowMass n hn δ (actualDiagonalCloudDifference p u) (actualDiagonalCloudDifference_l2 p u hu)=
      actualDegreeLowMass n hn δ (fun X=>V X-A X) (actualL2_sub _ _ hV hA) by congr 1]
    apply (actualOrdinaryLowMassSub n hn δ V A hV hA).trans
    have hAlo:actualDegreeLowMass n hn δ A hA≤ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi))*(n:ℝ≥0∞)*complexExchangeEnergy n u:=by
      unfold actualDegreeLowMass A hA
      rw [actualPhysicalBallTranslate,actualDiagonalCloudTranslateMass]
      exact actualLowConveyorBallOutput n hn δ hδ0 hδ u hu
    exact mul_le_mul_left' (add_le_add_left hAlo _) _
  · let p:Fin 2→ℤ:=Pi.single 1 1
    let A:=actualReverseConveyorCloudDifference (actualDiagonalCloudTranslate p u)
    let V:=actualTaggedDifference .verticalReverse u
    let hA:=actualReverseConveyorCloudDifference_l2 _ (actualDiagonalCloudTranslate_l2 p u hu)
    let hV:=actualTaggedDifference_l2 .verticalReverse u hu
    have he:actualDiagonalCloudDifference p u=(fun X=>V X-A X):=by
      funext X
      unfold A V actualTaggedDifference actualReverseTaggedDifference actualReverseTaggedShift actualDiagonalCloudTranslate actualDiagonalCloudDifference actualReverseConveyorCloudDifference p
      have hp:jointIndex 0 1=Pi.single (1:Fin 2) (1:ℤ):=by funext i;fin_cases i <;> simp [jointIndex]
      have ht (B:Finset Site):tyInvCloud B=jointShiftCloud (-(jointIndex 0 1)) B:=by
        rw [tyInvCloud_verticalShift]
        unfold jointShiftCloud
        change verticalShiftCloud (-1) B=verticalShiftCloud (-1) (horizontalShiftCloud 0 B)
        rw [horizontalShiftCloud_zero]
      change u (jointShiftCloud (-(Pi.single (1:Fin 2) 1)) X)-u X=u (tyInvCloud (predecessorCloud X))-u X-(u (jointShiftCloud (-(Pi.single (1:Fin 2) 1)) (predecessorCloud X))-u (jointShiftCloud (-(Pi.single (1:Fin 2) 1)) X))
      rw [←hp,ht (predecessorCloud X)]
      ring
    change actualDegreeLowMass n hn δ (actualDiagonalCloudDifference p u) _≤_
    rw [show actualDegreeLowMass n hn δ (actualDiagonalCloudDifference p u) (actualDiagonalCloudDifference_l2 p u hu)=
      actualDegreeLowMass n hn δ (fun X=>V X-A X) (actualL2_sub _ _ hV hA) by congr 1]
    apply (actualOrdinaryLowMassSub n hn δ V A hV hA).trans
    have hAlo:actualDegreeLowMass n hn δ A hA≤ENNReal.ofReal (2*(n:ℝ)*(δ/Real.pi))*(n:ℝ≥0∞)*complexExchangeEnergy n u:=by
      unfold actualDegreeLowMass A hA
      apply (actualLowReverseConveyorBallOutput n hn δ hδ0 hδ _ (actualDiagonalCloudTranslate_l2 p u hu)).trans_eq
      rw [actualCloudTranslateEnergy]
    exact mul_le_mul_left' (add_le_add_left hAlo _) _

#print axioms actualOrdinaryVerticalLowShiftMass
end
end ASEPTwoPin
