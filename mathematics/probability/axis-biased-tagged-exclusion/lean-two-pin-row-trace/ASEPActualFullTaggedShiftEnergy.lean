import ASEPActualOrdinaryTaggedPinLowering
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

theorem homogeneousSqMass_add (n:ℕ) (f g:Finset Site→ℂ):
    homogeneousSqMass n (fun B=>f B+g B)≤2*(homogeneousSqMass n f+homogeneousSqMass n g):=by
  have he:homogeneousSqMass n (fun B=>-g B)=homogeneousSqMass n g:=by
    unfold homogeneousSqMass;simp only [norm_neg]
  simpa only [sub_neg_eq_add,he] using homogeneousSqMass_sub n f (fun B=>-g B)

def actualJointCloudShiftEquiv (p:Fin 2→ℤ):Finset Site≃Finset Site:=
  ⟨jointShiftCloud p,jointShiftCloud (-p),
    by intro B;rw [jointShiftCloud_add,add_neg_cancel,jointShiftCloud_zero'],
    by intro B;rw [jointShiftCloud_add,neg_add_cancel,jointShiftCloud_zero']⟩

theorem actualDiagonalCloudTranslateMass (n:ℕ) (p:Fin 2→ℤ) (g:Finset Site→ℂ):
    homogeneousSqMass n (actualDiagonalCloudTranslate p g)=homogeneousSqMass n g:=by
  unfold homogeneousSqMass
  conv_rhs=>rw [←(actualJointCloudShiftEquiv (-p)).tsum_eq]
  apply tsum_congr;intro B
  change (if B.card=n then ENNReal.ofReal (‖g (jointShiftCloud (-p) B)‖^2) else 0)=
    if (jointShiftCloud (-p) B).card=n then ENNReal.ofReal (‖g (jointShiftCloud (-p) B)‖^2) else 0
  rw [jointShiftCloud_card]

theorem actualFullVerticalShiftEnergy (n:ℕ) (g:Finset Site→ℂ):
    homogeneousSqMass n (actualDiagonalCloudDifference (-(Pi.single (1:Fin 2) 1)) g)≤(n:ℝ≥0∞)*complexExchangeEnergy n g:=by
  have hp:jointIndex 0 1=Pi.single (1:Fin 2) (1:ℤ):=by funext i;fin_cases i <;> simp [jointIndex]
  unfold homogeneousSqMass actualDiagonalCloudDifference
  simp_rw [neg_neg,←hp,←tyCloud_joint]
  exact actualVerticalTranslationEnergy n g

theorem actualFullVerticalShiftEnergy_neg (n:ℕ) (g:Finset Site→ℂ):
    homogeneousSqMass n (actualDiagonalCloudDifference (Pi.single (1:Fin 2) 1) g)≤(n:ℝ≥0∞)*complexExchangeEnergy n g:=by
  have hp:jointIndex 0 1=Pi.single (1:Fin 2) (1:ℤ):=by funext i;fin_cases i <;> simp [jointIndex]
  have ht (B:Finset Site):tyInvCloud B=jointShiftCloud (-(jointIndex 0 1)) B:=by
    rw [tyInvCloud_verticalShift]
    unfold jointShiftCloud
    change verticalShiftCloud (-1) B=verticalShiftCloud (-1) (horizontalShiftCloud 0 B)
    rw [horizontalShiftCloud_zero]
  unfold homogeneousSqMass actualDiagonalCloudDifference
  simp_rw [←hp,←ht]
  exact actualInverseVerticalEnergy n g

theorem actualFullForwardTaggedShiftEnergy (n:ℕ) (g:Finset Site→ℂ):
    homogeneousSqMass n (actualForwardTaggedDifference g)≤4*(n:ℝ≥0∞)*complexExchangeEnergy n g:=by
  let p:Fin 2→ℤ:= -(Pi.single (1:Fin 2) 1)
  let A:=actualDiagonalCloudTranslate p (actualConveyorCloudDifference g)
  let B:=actualDiagonalCloudDifference p g
  have he:actualForwardTaggedDifference g=(fun X=>A X+B X):=by
    funext X
    unfold A B actualForwardTaggedDifference actualForwardTaggedShift actualDiagonalCloudTranslate actualDiagonalCloudDifference actualConveyorCloudDifference p
    have hp:jointIndex 0 1=Pi.single (1:Fin 2) (1:ℤ):=by funext i;fin_cases i <;> simp [jointIndex]
    rw [neg_neg,←hp,←tyCloud_joint]
    ring
  rw [he]
  apply (homogeneousSqMass_add n A B).trans
  have hA:homogeneousSqMass n A≤(n:ℝ≥0∞)*complexExchangeEnergy n g:=by unfold A;rw [actualDiagonalCloudTranslateMass];exact actualConveyorDifferenceMass n g
  have hB:=actualFullVerticalShiftEnergy n g
  apply (mul_le_mul_left' (add_le_add hA hB) 2).trans
  ring_nf
  exact le_rfl

theorem actualFullReverseTaggedShiftEnergy (n:ℕ) (g:Finset Site→ℂ):
    homogeneousSqMass n (actualReverseTaggedDifference g)≤4*(n:ℝ≥0∞)*complexExchangeEnergy n g:=by
  let p:Fin 2→ℤ:=Pi.single (1:Fin 2) 1
  let A:=actualReverseConveyorCloudDifference (actualDiagonalCloudTranslate p g)
  let B:=actualDiagonalCloudDifference p g
  have he:actualReverseTaggedDifference g=(fun X=>A X+B X):=by
    funext X
    unfold A B actualReverseTaggedDifference actualReverseTaggedShift actualDiagonalCloudTranslate actualDiagonalCloudDifference actualReverseConveyorCloudDifference p
    have hp:jointIndex 0 1=Pi.single (1:Fin 2) (1:ℤ):=by funext i;fin_cases i <;> simp [jointIndex]
    have ht (B:Finset Site):tyInvCloud B=jointShiftCloud (-(jointIndex 0 1)) B:=by
      rw [tyInvCloud_verticalShift]
      unfold jointShiftCloud
      change verticalShiftCloud (-1) B=verticalShiftCloud (-1) (horizontalShiftCloud 0 B)
      rw [horizontalShiftCloud_zero]
    rw [←hp,ht (predecessorCloud X)]
    ring
  rw [he]
  apply (homogeneousSqMass_add n A B).trans
  have hA:homogeneousSqMass n A≤(n:ℝ≥0∞)*complexExchangeEnergy n g:=by
    apply (actualReverseConveyorDifferenceMass n (actualDiagonalCloudTranslate p g)).trans
    rw [actualCloudTranslateEnergy]
  have hB:=actualFullVerticalShiftEnergy_neg n g
  apply (mul_le_mul_left' (add_le_add hA hB) 2).trans
  ring_nf
  exact le_rfl

#print axioms actualFullVerticalShiftEnergy
#print axioms actualFullVerticalShiftEnergy_neg
#print axioms actualFullForwardTaggedShiftEnergy
#print axioms actualFullReverseTaggedShiftEnergy
end
end ASEPTwoPin
