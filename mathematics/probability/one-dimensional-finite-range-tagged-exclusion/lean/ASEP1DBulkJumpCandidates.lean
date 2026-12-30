import ASEP1DInfiniteConfigHistoryCurrent
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
def bulkCandidates (D:Finset Site) (x:Site):Finset (Site×Site):=
  D.biUnion fun z=>{(z,unSqueezeSite x),(z,unSqueezeSite x-z)}
theorem bulkGate_ends_nonzero (z a:Site) (η:Site→Bool) (hg:actualPalmBulkGate z a η=true):
    a≠0 ∧ a+z≠0:=by
  unfold actualPalmBulkGate at hg
  split_ifs at hg with hh
  refine ⟨fun he=>hh (Or.inl he),?_⟩
  intro he
  exact hh (Or.inr (eq_neg_of_add_eq_zero_left he))
theorem bulkPermutation_change_endpoint (z a x:Site) (η:Site→Bool)
    (h:(η∘asepFiniteRangeArrowPermutation (z,some a)) x≠η x):
    x=squeezeSite a∨x=squeezeSite (a+z):=by
  by_contra! hn
  apply h
  change η (Equiv.swap (squeezeSite a) (squeezeSite (a+z)) x)=η x
  rw [Equiv.swap_apply_of_ne_of_ne hn.1 hn.2]
theorem bulkUpdate_change_candidate (D:Finset Site) (z a x:Site) (hz:z∈D) (η:Site→Bool)
    (h:asepFiniteRangeArrowUpdate (z,some a) η x≠η x):
    (z,a)∈bulkCandidates D x:=by
  unfold asepFiniteRangeArrowUpdate at h
  split_ifs at h with hg <;> try contradiction
  change actualPalmBulkGate z a η=true at hg
  obtain ⟨ha,haz⟩:=bulkGate_ends_nonzero z a η hg
  rcases bulkPermutation_change_endpoint z a x η h with he|he
  · have hx:unSqueezeSite x=a:=by rw [he,unSqueeze_squeeze _ ha]
    exact Finset.mem_biUnion.mpr ⟨z,hz,by simp [hx]⟩
  · have hx:unSqueezeSite x=a+z:=by rw [he,unSqueeze_squeeze _ haz]
    exact Finset.mem_biUnion.mpr ⟨z,hz,by simp [hx]⟩
theorem bulkCandidates_card (D:Finset Site) (x:Site):(bulkCandidates D x).card≤2*D.card:=by
  unfold bulkCandidates
  calc
    _≤∑z∈D,({(z,unSqueezeSite x),(z,unSqueezeSite x-z)}:Finset (Site×Site)).card:=Finset.card_biUnion_le
    _≤∑z∈D,2:=by
      apply Finset.sum_le_sum;intro z _
      exact (Finset.card_insert_le _ _).trans (by simp)
    _=2*D.card:=by simp [mul_comm]
#print axioms bulkGate_ends_nonzero
#print axioms bulkPermutation_change_endpoint
#print axioms bulkUpdate_change_candidate
#print axioms bulkCandidates_card
end
end ASEP1D
