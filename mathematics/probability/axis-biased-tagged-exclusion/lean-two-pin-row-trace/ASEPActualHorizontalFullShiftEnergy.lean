import ASEPActualFullTaggedShiftEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology UnitAddTorus
namespace ASEPTwoPin
noncomputable section

def actualFlipMarked (e:MarkedEdge):MarkedEdge:=((flipSite e.1.1,flipSite e.1.2),flipCloud e.2)
def actualFlipMarkedEquiv:MarkedEdge≃MarkedEdge:=⟨actualFlipMarked,actualFlipMarked,by intro e;rcases e with ⟨⟨a,b⟩,B⟩;simp [actualFlipMarked,flipSite_flip,flipCloud_flip],by intro e;rcases e with ⟨⟨a,b⟩,B⟩;simp [actualFlipMarked,flipSite_flip,flipCloud_flip]⟩

theorem actualGlobalEnergyFlip (n:ℕ) (g:Finset Site→ℂ):
    complexExchangeEnergy n (fun B=>g (flipCloud B))=complexExchangeEnergy n g:=by
  classical
  unfold complexExchangeEnergy
  conv_rhs=>rw [←actualFlipMarkedEquiv.tsum_eq]
  apply tsum_congr
  intro e
  change (if neighbor e.1.1 e.1.2 ∧ e.2.card=n then
    ENNReal.ofReal (‖g (flipCloud e.2)-g (flipCloud (swapSet e.1.1 e.1.2 e.2))‖^2) else 0)=
    if neighbor (flipSite e.1.1) (flipSite e.1.2)∧(flipCloud e.2).card=n then
      ENNReal.ofReal (‖g (flipCloud e.2)-g (swapSet (flipSite e.1.1) (flipSite e.1.2) (flipCloud e.2))‖^2) else 0
  rw [neighbor_flip,flipCloud_card,flipCloud_swap]

def actualFlipCloudEquiv:Finset Site≃Finset Site:=⟨flipCloud,flipCloud,flipCloud_flip,flipCloud_flip⟩
theorem actualHomogeneousMassFlip (n:ℕ) (g:Finset Site→ℂ):
    homogeneousSqMass n (fun B=>g (flipCloud B))=homogeneousSqMass n g:=by
  unfold homogeneousSqMass
  conv_rhs=>rw [←actualFlipCloudEquiv.tsum_eq]
  apply tsum_congr;intro B
  change (if B.card=n then _ else _)=(if (flipCloud B).card=n then _ else _)
  rw [flipCloud_card]
  rfl

theorem actualFullHorizontalShiftEnergy (n:ℕ) (g:Finset Site→ℂ):
    homogeneousSqMass n (actualDiagonalCloudDifference (-(Pi.single (0:Fin 2) 1)) g)≤(n:ℝ≥0∞)*complexExchangeEnergy n g:=by
  let F:=fun B=>g (flipCloud B)
  have h:=actualFullVerticalShiftEnergy n F
  have he:actualDiagonalCloudDifference (-(Pi.single (1:Fin 2) 1)) F=
    (fun B=>actualDiagonalCloudDifference (-(Pi.single (0:Fin 2) 1)) g (flipCloud B)):=by
    funext B
    unfold actualDiagonalCloudDifference F
    rw [neg_neg,neg_neg,flipCloud_jointShift]
    congr 3
    funext i;fin_cases i <;> simp [flipJointIndex,jointIndex]
  rw [he,actualHomogeneousMassFlip,actualGlobalEnergyFlip] at h
  exact h

theorem actualFullHorizontalShiftEnergy_neg (n:ℕ) (g:Finset Site→ℂ):
    homogeneousSqMass n (actualDiagonalCloudDifference (Pi.single (0:Fin 2) 1) g)≤(n:ℝ≥0∞)*complexExchangeEnergy n g:=by
  let F:=fun B=>g (flipCloud B)
  have h:=actualFullVerticalShiftEnergy_neg n F
  have he:actualDiagonalCloudDifference (Pi.single (1:Fin 2) 1) F=
    (fun B=>actualDiagonalCloudDifference (Pi.single (0:Fin 2) 1) g (flipCloud B)):=by
    funext B
    unfold actualDiagonalCloudDifference F
    rw [flipCloud_jointShift]
    congr 3
    funext i;fin_cases i <;> simp [flipJointIndex,jointIndex]
  rw [he,actualHomogeneousMassFlip,actualGlobalEnergyFlip] at h
  exact h

#print axioms actualGlobalEnergyFlip
#print axioms actualFullHorizontalShiftEnergy
#print axioms actualFullHorizontalShiftEnergy_neg
end
end ASEPTwoPin
