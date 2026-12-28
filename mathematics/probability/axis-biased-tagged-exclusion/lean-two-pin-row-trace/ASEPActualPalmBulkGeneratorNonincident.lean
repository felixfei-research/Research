import ASEPActualPalmGeneratorDegreeClosure
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualBulkDirectedMarkNonincident (ρ:ℝ) (a b:Site) (hab:a≠b) (B:Finset Site) (ha:a∉B) (hb:b∉B)
    (g:Finset Site→ℂ):
    actualBulkDirectedMarkOperator ρ a b g B=
      (Real.sqrt (ρ*(1-ρ)):ℂ)*(g (insert b B)-g (insert a B)):=by
  let w:=actualCylinderPermutationDifference (Equiv.swap a b) g
  have hw:w B=0:=actualBulkSwapDifferenceSameMembership a b g B (by simp [ha,hb])
  have hwab:w (insert b (insert a B))=0:=actualBulkSwapDifferenceSameMembership a b g _ (by simp)
  have hwa:w (insert a B)=g (insert b B)-g (insert a B):=by
    unfold w actualCylinderPermutationDifference actualCloudPermutation
    rw [Equiv.symm_swap]
    change g (swapSet a b (insert a B))-g (insert a B)=_
    rw [actualSwapInsertAway a b B hab ha hb]
  have hwb:w (insert b B)=g (insert a B)-g (insert b B):=by
    unfold w actualCylinderPermutationDifference actualCloudPermutation
    rw [Equiv.symm_swap,Equiv.swap_comm a b]
    change g (swapSet b a (insert b B))-g (insert b B)=_
    rw [actualSwapInsertAway b a B hab.symm hb ha]
  unfold actualBulkDirectedMarkOperator actualBulkDirectedRateBlock actualOccupiedBlock
  change actualVacancyBlock ρ b w B-actualVacancyBlock ρ a (actualVacancyBlock ρ b w) B=_
  rw [actualVacancyBlock_empty ρ b w B hb,actualVacancyBlock_empty ρ a _ B ha,
    actualVacancyBlock_empty ρ b w (insert a B) (by simp [hab.symm,hb]),actualVacancyBlock_empty ρ b w B hb,hw,hwa,hwb,hwab]
  ring

def actualPalmInsertionCoefficient (g:Finset Site→ℂ) (B:Finset Site) (x:Site):ℂ:=
  if x=0 then 0 else g (insert (squeezeSite x) B)

theorem actualPalmInsertionCoefficientOutside (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (B:Finset Site) (x:Site) (hx:x∉V.image unSqueezeSite):
    actualPalmInsertionCoefficient g B x=0:=by
  unfold actualPalmInsertionCoefficient
  split_ifs with h
  · rfl
  · apply hG
    intro he
    apply hx
    exact Finset.mem_image.mpr ⟨squeezeSite x,he (Finset.mem_insert_self _ _),unSqueeze_squeeze x h⟩

theorem actualPalmInsertionCoefficientSummable (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (B:Finset Site):
    Summable (actualPalmInsertionCoefficient g B):=
  summable_of_ne_finset_zero (s:=V.image unSqueezeSite) (actualPalmInsertionCoefficientOutside V g hG B)

def actualPalmBulkRowRemainder (ρ:ℝ) (z x:Site) (g:Finset Site→ℂ) (B:Finset Site):ℂ:=
  actualPalmBulkSiteOperator ρ z x g B-(Real.sqrt (ρ*(1-ρ)):ℂ)*actualPuncturedDifference z (actualPalmInsertionCoefficient g B) x

theorem actualPalmBulkRowRemainderOutside (ρ:ℝ) (z:Site) (hz:z≠0) (x:Site) (g:Finset Site→ℂ) (B:Finset Site)
    (hx:x∉actualPalmBulkAffectedSites B z):
    actualPalmBulkRowRemainder ρ z x g B=0:=by
  unfold actualPalmBulkRowRemainder actualPalmBulkSiteOperator actualPuncturedDifference
  split_ifs with h
  · simp
  · have hx0:x≠0:=fun he=>h (Or.inl he)
    have hy:x+z≠0:=fun he=>h (Or.inr (eq_neg_of_add_eq_zero_left he))
    obtain ⟨ha,hb⟩:=actualPalmBulkOutsideAffected B z x hx0 hy hx
    have hab:squeezeSite x≠squeezeSite (x+z):=by
      intro he
      have he':x=x+z:=by simpa [unSqueeze_squeeze x hx0,unSqueeze_squeeze (x+z) hy] using congrArg unSqueezeSite he
      exact hz (add_left_cancel (show x+z=x+0 by simpa using he'.symm))
    rw [actualBulkDirectedMarkNonincident ρ _ _ hab B ha hb g]
    simp [actualPalmInsertionCoefficient,hx0,hy]

#print axioms actualBulkDirectedMarkNonincident
#print axioms actualPalmInsertionCoefficientSummable
#print axioms actualPalmBulkRowRemainderOutside
end
end ASEPTwoPin
