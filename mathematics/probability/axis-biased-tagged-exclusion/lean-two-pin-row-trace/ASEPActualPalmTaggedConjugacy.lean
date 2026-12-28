import ASEPActualPalmTaggedSite
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

/-- Physical direction labels here refer to the tag jump, not the coefficient lookup. -/
def actualPalmTaggedDifference (j:TaggedShiftKind) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  match j with
  | .horizontalForward=>actualTaggedDifference .horizontalReverse g B
  | .horizontalReverse=>actualTaggedDifference .horizontalForward g B
  | .verticalForward=>g (predecessorCloud (tyInvCloud B))-g B
  | .verticalReverse=>g (tyCloud (successorCloud B))-g B

def actualPalmConjugateKind (j:TaggedShiftKind):TaggedShiftKind:=
  match j with
  | .horizontalForward=>.horizontalReverse
  | .horizontalReverse=>.horizontalForward
  | .verticalForward=>.verticalReverse
  | .verticalReverse=>.verticalForward

theorem actualPalmNorthConjugacy (g:Finset Site→ℂ) (B:Finset Site):
    actualPalmTaggedDifference .verticalForward g B=
      actualTaggedDifference .verticalReverse (fun C=>g (tyCloud C)) (tyInvCloud B):=by
  change g (predecessorCloud (tyInvCloud B))-g B=
    g (tyCloud (tyInvCloud (predecessorCloud (tyInvCloud B))))-g (tyCloud (tyInvCloud B))
  rw [tyCloud_tyInvCloud,tyCloud_tyInvCloud]

theorem actualPalmSouthConjugacy (g:Finset Site→ℂ) (B:Finset Site):
    actualPalmTaggedDifference .verticalReverse g B=
      actualTaggedDifference .verticalForward (fun C=>g (tyCloud C)) (tyInvCloud B):=by
  change g (tyCloud (successorCloud B))-g B=
    g (tyCloud (successorCloud (tyCloud (tyInvCloud B))))-g (tyCloud (tyInvCloud B))
  rw [tyCloud_tyInvCloud]

theorem actualTyInputEnergy (n:ℕ) (f:Finset Site→ℂ):
    complexExchangeEnergy n (fun B=>f (tyCloud B))=complexExchangeEnergy n f:=by
  have h (B:Finset Site):actualDiagonalCloudTranslate (-(Pi.single (1:Fin 2) 1)) f B=f (tyCloud B):=by
    unfold actualDiagonalCloudTranslate
    rw [neg_neg]
    have he:jointIndex 0 1=Pi.single (1:Fin 2) (1:ℤ):=by funext i;fin_cases i <;> simp [jointIndex]
    rw [←he,tyCloud_joint]
  simp_rw [←h]
  exact actualCloudTranslateEnergy n _ f

theorem actualTyInvMass (n:ℕ) (f:Finset Site→ℂ):
    homogeneousSqMass n (fun B=>f (tyInvCloud B))=homogeneousSqMass n f:=by
  unfold homogeneousSqMass
  have h:=tyCloudEquiv.symm.tsum_eq (fun B:Finset Site=>if B.card=n then ENNReal.ofReal (‖f B‖^2) else 0)
  simpa only [tyCloudEquiv,Equiv.coe_fn_symm_mk,Finset.card_map,tyInvCloud] using h

theorem actualPalmTaggedDifferenceEnergy (j:TaggedShiftKind) (n:ℕ) (g:Finset Site→ℂ):
    homogeneousSqMass n (actualPalmTaggedDifference j g)≤4*(n:ℝ≥0∞)*complexExchangeEnergy n g:=by
  cases j
  · exact actualTaggedDifferenceEnergy .horizontalReverse n g
  · exact actualTaggedDifferenceEnergy .horizontalForward n g
  · have he:actualPalmTaggedDifference .verticalForward g=fun B=>actualTaggedDifference .verticalReverse (fun C=>g (tyCloud C)) (tyInvCloud B):=funext (actualPalmNorthConjugacy g)
    rw [he,actualTyInvMass]
    exact (actualTaggedDifferenceEnergy .verticalReverse n _).trans_eq (by rw [actualTyInputEnergy])
  · have he:actualPalmTaggedDifference .verticalReverse g=fun B=>actualTaggedDifference .verticalForward (fun C=>g (tyCloud C)) (tyInvCloud B):=funext (actualPalmSouthConjugacy g)
    rw [he,actualTyInvMass]
    exact (actualTaggedDifferenceEnergy .verticalForward n _).trans_eq (by rw [actualTyInputEnergy])

theorem actualVacancyCloudPermutationCovariant (ρ:ℝ) (e:Site≃Site) (a:Site) (g:Finset Site→ℂ) (B:Finset Site):
    actualVacancyBlock ρ a (actualCloudPermutation e g) B=
      actualCloudPermutation e (actualVacancyBlock ρ (e.symm a) g) B:=by
  by_cases ha:a∈B
  · have he:= (actualCloudPinMembership e a B).2 ha
    rw [actualVacancyBlock_occ _ _ _ _ ha]
    unfold actualCloudPermutation
    rw [actualVacancyBlock_occ _ _ _ _ he,Finset.map_erase]
    rfl
  · have he:=fun h=>ha ((actualCloudPinMembership e a B).1 h)
    rw [actualVacancyBlock_empty _ _ _ _ ha]
    unfold actualCloudPermutation
    rw [actualVacancyBlock_empty _ _ _ _ he,Finset.map_insert]
    rfl

#print axioms actualPalmNorthConjugacy
#print axioms actualPalmSouthConjugacy
#print axioms actualPalmTaggedDifferenceEnergy
#print axioms actualVacancyCloudPermutationCovariant
end
end ASEPTwoPin
