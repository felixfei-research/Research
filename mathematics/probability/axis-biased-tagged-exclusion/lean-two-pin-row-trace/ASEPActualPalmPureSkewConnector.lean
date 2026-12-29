import ASEPActualPalmHomogeneousVacancyBlocks
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPureSkewConnector (ρ:ℝ) (a b:Site) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
    actualVacancyBlock ρ b (actualCloudPermutation (Equiv.swap a b) g) B-
      actualVacancyBlock ρ a (actualCloudPermutation (Equiv.swap a b) g) B

def actualPinNumberCoeff (a:Site) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=if a∈B then g B else 0

theorem actualBulkDirectedMarkSkewSplit (ρ:ℝ) (a b:Site) (hab:a≠b) (g:Finset Site→ℂ) (B:Finset Site):
    actualBulkDirectedMarkOperator ρ a b g B-actualBulkDirectedMarkOperator ρ b a g B=
      actualPureSkewConnector ρ a b g B-(actualVacancyBlock ρ b g B-actualVacancyBlock ρ a g B):=by
  unfold actualBulkDirectedMarkOperator
  rw [Equiv.swap_comm b a]
  let U:=actualCloudPermutation (Equiv.swap a b) g
  have h:=congrFun (actualBulkDirectedRateDefect ρ a b hab (fun C=>U C-g C)) B
  have h1:=congrFun (actualVacancyBlockSub ρ a U g) B
  have h2:=congrFun (actualVacancyBlockSub ρ b U g) B
  unfold actualPureSkewConnector
  change actualBulkDirectedRateBlock ρ a b (fun C=>U C-g C) B-actualBulkDirectedRateBlock ρ b a (fun C=>U C-g C) B=_
  unfold U at h h1 h2 ⊢
  linear_combination -h-h1+h2

theorem actualSwapEraseBoth (a b:Site) (hab:a≠b) (B:Finset Site) (ha:a∈B) (hb:b∈B):
    swapSet a b (B.erase a)=B.erase b:=by
  ext z
  rw [swapSet_mem,Finset.mem_erase,Finset.mem_erase]
  by_cases hza:z=a
  · subst z;simp [hab,hab.symm,hb,ha]
  · by_cases hzb:z=b
    · subst z;simp [hab,ha,hb]
    · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
      simp [hza,hzb]

theorem actualSwapEraseOnly (a b:Site) (hab:a≠b) (B:Finset Site) (ha:a∈B) (hb:b∉B):
    swapSet a b (B.erase a)=B.erase a:=by
  apply swapSet_fixed_of_both
  simp [Finset.mem_erase,hb]

theorem actualPureSkewConnectorHomogeneousRaise (ρ:ℝ) (a b:Site) (hab:a≠b) (n:ℕ)
    (g:Finset Site→ℂ) (hg:∀B,B.card≠n→g B=0) (B:Finset Site) (hB:B.card=n+1):
    actualPureSkewConnector ρ a b g B=
      (Real.sqrt (ρ*(1-ρ)):ℂ)*
       ((actualPinCreation a g B-actualPinCreation b g B)+
         2*(actualPinCreation b (actualPinNumberCoeff a g) B-actualPinCreation a (actualPinNumberCoeff b g) B)):=by
  let U:=actualCloudPermutation (Equiv.swap a b) g
  have hU:=actualCloudPermutationHomogeneous (Equiv.swap a b) n g hg
  unfold actualPureSkewConnector
  rw [actualVacancyHomogeneousRaise ρ b n U hU B hB,actualVacancyHomogeneousRaise ρ a n U hU B hB]
  unfold actualPinCreation actualPinNumberCoeff
  by_cases ha:a∈B <;> by_cases hb:b∈B
  · simp only [ha,hb,if_true,Finset.mem_erase,hab,Ne.symm hab,not_false_eq_true,true_and]
    change -(Real.sqrt (ρ*(1-ρ)):ℂ)*g (swapSet a b (B.erase b))-
      (-(Real.sqrt (ρ*(1-ρ)):ℂ)*g (swapSet a b (B.erase a)))=_
    rw [←show swapSet b a (B.erase b)=swapSet a b (B.erase b) by unfold swapSet;rw [Equiv.swap_comm],
      actualSwapEraseBoth b a hab.symm B hb ha,actualSwapEraseBoth a b hab B ha hb]
    simp [hab,hab.symm]
    ring
  · simp only [ha,hb,if_true,if_false,Finset.mem_erase,hab,Ne.symm hab,not_false_eq_true,true_and,and_false]
    change -(Real.sqrt (ρ*(1-ρ)):ℂ)*0-(-(Real.sqrt (ρ*(1-ρ)):ℂ)*g (swapSet a b (B.erase a)))=_
    rw [actualSwapEraseOnly a b hab B ha hb];ring
  · simp only [ha,hb,if_true,if_false,Finset.mem_erase,hab,Ne.symm hab,not_false_eq_true,true_and,and_false]
    change -(Real.sqrt (ρ*(1-ρ)):ℂ)*g (swapSet a b (B.erase b))-(-(Real.sqrt (ρ*(1-ρ)):ℂ)*0)=_
    rw [←show swapSet b a (B.erase b)=swapSet a b (B.erase b) by unfold swapSet;rw [Equiv.swap_comm],
        actualSwapEraseOnly b a hab.symm B hb ha]
    ring
  · simp [ha,hb]

theorem actualPureSkewConnectorHomogeneousPreserve (ρ:ℝ) (a b:Site) (n:ℕ)
    (g:Finset Site→ℂ) (hg:∀B,B.card≠n→g B=0) (B:Finset Site) (hB:B.card=n):
    actualPureSkewConnector ρ a b g B=
      (2*(ρ:ℂ)-1)*((if b∈B then actualCloudPermutation (Equiv.swap a b) g B else 0)-
        (if a∈B then actualCloudPermutation (Equiv.swap a b) g B else 0)):=by
  unfold actualPureSkewConnector
  rw [actualVacancyHomogeneousPreserve ρ b n _ (actualCloudPermutationHomogeneous _ n g hg) B hB,
    actualVacancyHomogeneousPreserve ρ a n _ (actualCloudPermutationHomogeneous _ n g hg) B hB]
  ring

#print axioms actualBulkDirectedMarkSkewSplit
#print axioms actualPureSkewConnectorHomogeneousRaise
#print axioms actualPureSkewConnectorHomogeneousPreserve
end
end ASEPTwoPin
