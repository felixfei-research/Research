import ASEPActualPalmRawCorrectorArrowCovariance
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualCloudPermutationHomogeneous (e:Site≃Site) (n:ℕ) (g:Finset Site→ℂ)
    (hg:∀B,B.card≠n→g B=0):∀B,B.card≠n→actualCloudPermutation e g B=0:=by
  intro B hB
  unfold actualCloudPermutation
  exact hg _ (by simpa using hB)

theorem actualPalmTaggedDifferenceHomogeneous (j:TaggedShiftKind) (n:ℕ) (g:Finset Site→ℂ)
    (hg:∀B,B.card≠n→g B=0):∀B,B.card≠n→actualPalmTaggedDifference j g B=0:=by
  intro B hB
  rw [actualPalmTaggedDifferenceExact,actualCloudPermutationHomogeneous _ n g hg B hB,hg B hB,sub_self]

theorem actualVacancyHomogeneousRaise (ρ:ℝ) (a:Site) (n:ℕ) (g:Finset Site→ℂ)
    (hg:∀B,B.card≠n→g B=0) (B:Finset Site) (hB:B.card=n+1):
    actualVacancyBlock ρ a g B=-(Real.sqrt (ρ*(1-ρ)):ℂ)*actualPinCreation a g B:=by
  have hN:B.card≠n:=by omega
  by_cases ha:a∈B
  · rw [actualVacancyBlock_occ _ _ _ _ ha,actualPinCreation,if_pos ha,hg B hN]
    ring
  · rw [actualVacancyBlock_empty _ _ _ _ ha,actualPinCreation,if_neg ha,hg B hN,hg (insert a B) (by rw [Finset.card_insert_of_notMem ha,hB];omega)]
    ring

theorem actualVacancyHomogeneousPreserve (ρ:ℝ) (a:Site) (n:ℕ) (g:Finset Site→ℂ)
    (hg:∀B,B.card≠n→g B=0) (B:Finset Site) (hB:B.card=n):
    actualVacancyBlock ρ a g B=(1-(ρ:ℂ))*g B+(2*(ρ:ℂ)-1)*(if a∈B then g B else 0):=by
  by_cases ha:a∈B
  · rw [actualVacancyBlock_occ _ _ _ _ ha,if_pos ha,hg (B.erase a) (by
      have h:=Finset.card_erase_add_one ha;omega)]
    ring
  · rw [actualVacancyBlock_empty _ _ _ _ ha,if_neg ha,hg (insert a B) (by rw [Finset.card_insert_of_notMem ha];omega)]
    ring

theorem actualVacancyHomogeneousLower (ρ:ℝ) (a:Site) (n:ℕ) (g:Finset Site→ℂ)
    (hg:∀B,B.card≠n+1→g B=0) (B:Finset Site) (hB:B.card=n):
    actualVacancyBlock ρ a g B=-(Real.sqrt (ρ*(1-ρ)):ℂ)*pinSlice a g B:=by
  have hN:B.card≠n+1:=by omega
  by_cases ha:a∈B
  · rw [actualVacancyBlock_occ _ _ _ _ ha,pinSlice,if_pos ha,hg B hN,hg (B.erase a) (by
      have h:=Finset.card_erase_add_one ha;omega)]
    ring
  · rw [actualVacancyBlock_empty _ _ _ _ ha,pinSlice,if_neg ha,hg B hN]
    ring

theorem actualPalmTagSkewRaisingExact (ρ:ℝ) (j:TaggedShiftKind) (n:ℕ) (g:Finset Site→ℂ)
    (hg:∀B,B.card≠n→g B=0) (B:Finset Site) (hB:B.card=n+1):
    actualPalmTaggedMarkOperator ρ j g B-actualPalmTaggedMarkOperator ρ (actualPalmReverseTagKind j) g B=
      -(Real.sqrt (ρ*(1-ρ)):ℂ)*
        (actualPinCreation (squeezeSite (actualPalmDirection j)) (actualPalmTaggedDifference j g) B-
         actualPinCreation (squeezeSite (-actualPalmDirection j)) (actualPalmTaggedDifference (actualPalmReverseTagKind j) g) B):=by
  unfold actualPalmTaggedMarkOperator
  rw [actualVacancyHomogeneousRaise ρ _ n _ (actualPalmTaggedDifferenceHomogeneous j n g hg) B hB,
    actualVacancyHomogeneousRaise ρ _ n _ (actualPalmTaggedDifferenceHomogeneous (actualPalmReverseTagKind j) n g hg) B hB,
    actualPalmReverseTagDirection]
  ring

theorem actualPalmTagSkewPreservingExact (ρ:ℝ) (j:TaggedShiftKind) (n:ℕ) (g:Finset Site→ℂ)
    (hg:∀B,B.card≠n→g B=0) (B:Finset Site) (hB:B.card=n):
    actualPalmTaggedMarkOperator ρ j g B-actualPalmTaggedMarkOperator ρ (actualPalmReverseTagKind j) g B=
      (1-(ρ:ℂ))*(actualPalmTaggedDifference j g B-actualPalmTaggedDifference (actualPalmReverseTagKind j) g B)+
      (2*(ρ:ℂ)-1)*((if squeezeSite (actualPalmDirection j)∈B then actualPalmTaggedDifference j g B else 0)-
        (if squeezeSite (-actualPalmDirection j)∈B then actualPalmTaggedDifference (actualPalmReverseTagKind j) g B else 0)):=by
  unfold actualPalmTaggedMarkOperator
  rw [actualVacancyHomogeneousPreserve ρ _ n _ (actualPalmTaggedDifferenceHomogeneous j n g hg) B hB,
    actualVacancyHomogeneousPreserve ρ _ n _ (actualPalmTaggedDifferenceHomogeneous (actualPalmReverseTagKind j) n g hg) B hB,
    actualPalmReverseTagDirection]
  ring

#print axioms actualVacancyHomogeneousRaise
#print axioms actualVacancyHomogeneousPreserve
#print axioms actualVacancyHomogeneousLower
#print axioms actualPalmTagSkewRaisingExact
#print axioms actualPalmTagSkewPreservingExact
end
end ASEPTwoPin
