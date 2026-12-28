import ASEPActualPalmPhysicalCylinderAdjoint
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualDegreeAtMost (m:ℕ) (g:Finset Site→ℂ):Prop:=∀B,m<B.card→g B=0

theorem actualCloudPermutationDegreeBound (m:ℕ) (e:Site≃Site) (g:Finset Site→ℂ)
    (h:actualDegreeAtMost m g):actualDegreeAtMost m (actualCloudPermutation e g):=by
  intro B hB
  unfold actualCloudPermutation
  apply h
  simpa using hB

theorem actualCloudToggleCardLower (a:Site) (B:Finset Site): B.card≤(actualCloudToggle a B).card+1:=by
  unfold actualCloudToggle
  split_ifs with h
  · rw [Finset.card_erase_of_mem h]
    have:=Finset.card_pos.mpr ⟨a,h⟩
    omega
  · rw [Finset.card_insert_of_notMem h]
    omega

theorem actualVacancyBlockDegreeBound (ρ:ℝ) (a:Site) (m:ℕ) (g:Finset Site→ℂ)
    (h:actualDegreeAtMost m g):actualDegreeAtMost (m+1) (actualVacancyBlock ρ a g):=by
  intro B hB
  have h1:m<B.card:=by omega
  have h2:m<(actualCloudToggle a B).card:=by have:=actualCloudToggleCardLower a B;omega
  rw [actualVacancyBlockToggle,h B h1,h _ h2]
  simp

theorem actualPalmTaggedMarkDegreeBound (ρ:ℝ) (j:TaggedShiftKind) (m:ℕ) (g:Finset Site→ℂ)
    (h:actualDegreeAtMost m g):actualDegreeAtMost (m+1) (actualPalmTaggedMarkOperator ρ j g):=by
  unfold actualPalmTaggedMarkOperator
  apply actualVacancyBlockDegreeBound ρ _ m _ 
  intro B hB
  rw [actualPalmTaggedDifferenceExact,actualCloudPermutationDegreeBound m _ g h B hB,h B hB,sub_self]

theorem actualBulkSwapDifferenceSameMembership (a b:Site) (g:Finset Site→ℂ) (B:Finset Site)
    (h:a∈B↔b∈B):actualCylinderPermutationDifference (Equiv.swap a b) g B=0:=by
  unfold actualCylinderPermutationDifference actualCloudPermutation
  rw [Equiv.symm_swap]
  change g (swapSet a b B)-g B=0
  rw [swapSet_fixed_of_both a b B h,sub_self]

theorem actualBulkToggleTwoDegree (a b:Site) (hab:a≠b) (m:ℕ) (g:Finset Site→ℂ)
    (h:actualDegreeAtMost m g) (B:Finset Site) (hB:m+1<B.card):
    actualCylinderPermutationDifference (Equiv.swap a b) g (actualCloudToggle b (actualCloudToggle a B))=0:=by
  by_cases ha:a∈B <;> by_cases hb:b∈B
  · apply actualBulkSwapDifferenceSameMembership
    rw [actualCloudToggleOther b a hab.symm,actualCloudToggleMem,actualCloudToggleMem,actualCloudToggleOther a b hab]
    simp [ha,hb]
  · have hc:(actualCloudToggle b (actualCloudToggle a B)).card=B.card:=by
      have hb':b∉B.erase a:=fun h=>hb (Finset.mem_of_mem_erase h)
      unfold actualCloudToggle
      rw [if_pos ha,if_neg hb',Finset.card_insert_of_notMem hb',Finset.card_erase_of_mem ha]
      have:=Finset.card_pos.mpr ⟨a,ha⟩
      omega
    unfold actualCylinderPermutationDifference
    rw [actualCloudPermutationDegreeBound m _ g h _ (by omega),h _ (by omega),sub_self]
  · have hb':b∈insert a B:=Finset.mem_insert_of_mem hb
    have hc:(actualCloudToggle b (actualCloudToggle a B)).card=B.card:=by
      unfold actualCloudToggle
      rw [if_neg ha,if_pos hb',Finset.card_erase_of_mem hb',Finset.card_insert_of_notMem ha]
      omega
    unfold actualCylinderPermutationDifference
    rw [actualCloudPermutationDegreeBound m _ g h _ (by omega),h _ (by omega),sub_self]
  · apply actualBulkSwapDifferenceSameMembership
    rw [actualCloudToggleOther b a hab.symm,actualCloudToggleMem,actualCloudToggleMem,actualCloudToggleOther a b hab]
    simp [ha,hb]

theorem actualBulkDirectedMarkDegreeBound (ρ:ℝ) (a b:Site) (hab:a≠b) (m:ℕ) (g:Finset Site→ℂ)
    (h:actualDegreeAtMost m g):
    actualDegreeAtMost (m+1) (actualBulkDirectedMarkOperator ρ a b g):=by
  intro B hB
  let w:=actualCylinderPermutationDifference (Equiv.swap a b) g
  have hw:actualDegreeAtMost m w:=by
    intro C hC
    unfold w actualCylinderPermutationDifference
    rw [actualCloudPermutationDegreeBound m _ g h C hC,h C hC,sub_self]
  have h1:m<B.card:=by omega
  have h2:m<(actualCloudToggle a B).card:=by have:=actualCloudToggleCardLower a B;omega
  have h3:m<(actualCloudToggle b B).card:=by have:=actualCloudToggleCardLower b B;omega
  have hh:=actualBulkToggleTwoDegree a b hab m g h B hB
  unfold actualBulkDirectedMarkOperator actualBulkDirectedRateBlock actualOccupiedBlock
  change actualVacancyBlock ρ b w B-actualVacancyBlock ρ a (actualVacancyBlock ρ b w) B=0
  simp_rw [actualVacancyBlockToggle]
  rw [hw B h1,hw _ h2,hw _ h3]
  change _=0
  have h4:w (actualCloudToggle b (actualCloudToggle a B))=0:=hh
  rw [h4]
  ring

#print axioms actualPalmTaggedMarkDegreeBound
#print axioms actualBulkDirectedMarkDegreeBound
end
end ASEPTwoPin
