import ASEPActualPalmPureAnchorCancellation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPinNumberSlicedPermutation (e:Site≃Site) (b:Site) (g:Finset Site→ℂ) (B:Finset Site):
    actualPinNumberCoeff b (actualCloudPermutation e g) B=
      actualPinCreation b (actualCloudPermutation e (pinSlice (e.symm b) g)) B:=by
  unfold actualPinNumberCoeff actualPinCreation
  by_cases hb:b∈B
  · rw [if_pos hb,if_pos hb,←actualPinPermutationCovariant]
    unfold pinSlice
    rw [if_neg (Finset.not_mem_erase _ _),Finset.insert_erase hb]
  · simp [hb]

theorem actualSwapOnlyPin (a b:Site) (hab:a≠b) (B:Finset Site) (ha:a∈B) (hb:b∉B):
    swapSet a b B=insert b (B.erase a):=by
  ext z
  rw [swapSet_mem,Finset.mem_insert,Finset.mem_erase]
  by_cases hza:z=a
  · subst z;simp [hab,hb]
  · by_cases hzb:z=b
    · subst z;simp [ha]
    · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
      simp [hza,hzb]

theorem actualSwapPinNumberDifference (a b:Site) (hab:a≠b) (g:Finset Site→ℂ) (B:Finset Site):
    actualPinNumberCoeff b (actualCloudPermutation (Equiv.swap a b) g) B-
      actualPinNumberCoeff a (actualCloudPermutation (Equiv.swap a b) g) B=
      actualPinCreation b (pinSlice a g) B-actualPinCreation a (pinSlice b g) B:=by
  unfold actualPinNumberCoeff actualPinCreation
  by_cases ha:a∈B <;> by_cases hb:b∈B
  · simp [ha,hb,pinSlice,Finset.mem_erase,hab,hab.symm]
  · simp only [ha,hb,if_true,if_false,zero_sub,pinSlice,Finset.mem_erase];simp only [hb,and_false,if_false]
    unfold actualCloudPermutation
    rw [Equiv.symm_swap]
    change -g (swapSet a b B) = -g (insert b (B.erase a))
    rw [actualSwapOnlyPin a b hab B ha hb]
  · simp only [ha,hb,if_true,if_false,sub_zero,pinSlice,Finset.mem_erase];simp only [ha,and_false,if_false]
    unfold actualCloudPermutation
    rw [Equiv.symm_swap]
    change g (swapSet a b B) = g (insert a (B.erase b))
    rw [swapSet_symm,actualSwapOnlyPin b a hab.symm B hb ha]
  · simp [ha,hb]

theorem actualPalmRemovedConnectorAnchorPreserve (ρ:ℝ) (j:TaggedShiftKind) (n:ℕ)
    (g:Finset Site→ℂ) (hg:∀B,B.card≠n→g B=0) (B:Finset Site) (hB:B.card=n):
    actualPalmRemovedConnectorAnchor ρ j g B=
      (1-(ρ:ℂ))*(actualCloudPermutation (actualPalmSiteEquiv j) g B-
        actualCloudPermutation (actualPalmSiteEquiv j).symm g B)+
      (2*(ρ:ℂ)-1)*
      ((actualPinCreation (squeezeSite (actualPalmDirection j))
         (fun A=>actualCloudPermutation (actualPalmSiteEquiv j) (pinSlice (squeezeSite (-actualPalmDirection j)) g) A-
          pinSlice (squeezeSite (-actualPalmDirection j)) g A) B)-
       (actualPinCreation (squeezeSite (-actualPalmDirection j))
         (fun A=>actualCloudPermutation (actualPalmSiteEquiv j).symm (pinSlice (squeezeSite (actualPalmDirection j)) g) A-
          pinSlice (squeezeSite (actualPalmDirection j)) g A) B)):=by
  let a:=squeezeSite (-actualPalmDirection j)
  let b:=squeezeSite (actualPalmDirection j)
  let U:=actualPalmSiteEquiv j
  have hab:U a=b:=actualPalmSiteReverseLanding j
  have hba:U.symm b=a:=(Equiv.symm_apply_eq _).2 hab.symm
  have hSub:∀x (f h:Finset Site→ℂ),actualPinCreation x (fun C=>f C-h C) B=actualPinCreation x f B-actualPinCreation x h B:=by
    intro x f h;unfold actualPinCreation;split_ifs <;> simp
  unfold actualPalmRemovedConnectorAnchor actualPalmTagPureSkew
  change actualVacancyBlock ρ b (actualCloudPermutation U g) B-actualVacancyBlock ρ a (actualCloudPermutation U.symm g) B-
    actualPureSkewConnector ρ a b g B=_
  rw [actualVacancyHomogeneousPreserve ρ b n _ (actualCloudPermutationHomogeneous U n g hg) B hB,
    actualVacancyHomogeneousPreserve ρ a n _ (actualCloudPermutationHomogeneous U.symm n g hg) B hB,
    actualPureSkewConnectorHomogeneousPreserve ρ a b n g hg B hB]
  change (1-(ρ:ℂ))*actualCloudPermutation U g B+(2*(ρ:ℂ)-1)*actualPinNumberCoeff b (actualCloudPermutation U g) B-
    ((1-(ρ:ℂ))*actualCloudPermutation U.symm g B+(2*(ρ:ℂ)-1)*actualPinNumberCoeff a (actualCloudPermutation U.symm g) B)-
    (2*(ρ:ℂ)-1)*(actualPinNumberCoeff b (actualCloudPermutation (Equiv.swap a b) g) B-
      actualPinNumberCoeff a (actualCloudPermutation (Equiv.swap a b) g) B)=_
  rw [actualSwapPinNumberDifference a b (actualPalmPinEndpointsDistinct j) g B,
    actualPinNumberSlicedPermutation U b,actualPinNumberSlicedPermutation U.symm a]
  rw [hba,Equiv.symm_symm,hab]
  change _=(1-(ρ:ℂ))*(actualCloudPermutation U g B-actualCloudPermutation U.symm g B)+
    (2*(ρ:ℂ)-1)*(actualPinCreation b (fun A=>actualCloudPermutation U (pinSlice a g) A-pinSlice a g A) B-
    actualPinCreation a (fun A=>actualCloudPermutation U.symm (pinSlice b g) A-pinSlice b g A) B)
  rw [hSub,hSub]
  ring

#print axioms actualPalmRemovedConnectorAnchorPreserve
end
end ASEPTwoPin
