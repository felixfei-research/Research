import ASEPActualPalmBulkGeneratorNonincident
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmBulkAffectedSitesCard (V:Finset Site) (z:Site):
    (actualPalmBulkAffectedSites V z).card≤2*V.card:=by
  unfold actualPalmBulkAffectedSites
  exact (Finset.card_union_le _ _).trans (by rw [Finset.card_map];have h:(V.image unSqueezeSite).card≤V.card:=Finset.card_image_le;omega)

theorem actualPalmInsertionDifferenceOutside (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (B:Finset Site) (z x:Site) (hx:x∉actualPalmBulkAffectedSites V z):
    actualPuncturedDifference z (actualPalmInsertionCoefficient g B) x=0:=by
  unfold actualPuncturedDifference
  split_ifs with h
  · rfl
  · have h1:x∉V.image unSqueezeSite:=fun h'=>hx (Finset.mem_union_left _ h')
    have h2:x+z∉V.image unSqueezeSite:=by
      intro he
      apply hx
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x+z,he,by simp⟩)
    rw [actualPalmInsertionCoefficientOutside V g hG B _ h1,actualPalmInsertionCoefficientOutside V g hG B _ h2,sub_self]

theorem actualPalmBulkGeneratorRowFormula (ρ:ℝ) (V:Finset Site) (z:Site) (hz:z≠0) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (B:Finset Site):
    (∑x∈actualPalmBulkAffectedSites V z,actualPalmBulkSiteOperator ρ z x g B)=
      (∑x∈actualPalmBulkAffectedSites B z,actualPalmBulkRowRemainder ρ z x g B)+
        (Real.sqrt (ρ*(1-ρ)):ℂ)*(g (insert (squeezeSite (-z)) B)-g (insert (squeezeSite z) B)):=by
  let s:ℂ:=Real.sqrt (ρ*(1-ρ))
  let F:=fun x=>actualPalmBulkSiteOperator ρ z x g B
  let R:=fun x=>actualPalmBulkRowRemainder ρ z x g B
  let D:=actualPuncturedDifference z (actualPalmInsertionCoefficient g B)
  have hR:Summable R:=summable_of_ne_finset_zero (s:=actualPalmBulkAffectedSites B z) (fun x hx=>actualPalmBulkRowRemainderOutside ρ z hz x g B hx)
  have hD:Summable D:=summable_of_ne_finset_zero (s:=actualPalmBulkAffectedSites V z) (actualPalmInsertionDifferenceOutside V g hG B z)
  have hF:∀x,F x=R x+s*D x:=by
    intro x
    unfold F R D actualPalmBulkRowRemainder
    ring
  change (∑x∈actualPalmBulkAffectedSites V z,F x)=(∑x∈actualPalmBulkAffectedSites B z,R x)+_
  rw [←tsum_eq_sum (L:=SummationFilter.unconditional Site) (f:=F) (s:=actualPalmBulkAffectedSites V z)
    (fun x hx=>by unfold F;rw [actualPalmBulkSiteOperatorOutside ρ V z x g hG hx];rfl),
    ←tsum_eq_sum (L:=SummationFilter.unconditional Site) (f:=R) (s:=actualPalmBulkAffectedSites B z)
      (fun x hx=>actualPalmBulkRowRemainderOutside ρ z hz x g B hx)]
  simp_rw [hF]
  rw [hR.tsum_add (hD.mul_left s),tsum_mul_left]
  unfold D
  rw [actualPuncturedDivergence z hz _ (actualPalmInsertionCoefficientSummable V g hG B) (by simp [actualPalmInsertionCoefficient])]
  simp [actualPalmInsertionCoefficient,hz,neg_ne_zero.mpr hz,s]

#print axioms actualPalmBulkAffectedSitesCard
#print axioms actualPalmBulkGeneratorRowFormula
end
end ASEPTwoPin
