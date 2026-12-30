import ASEP1DOrdinaryTagUpdate
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
theorem squeeze_injective_nonzero {x y:ℤ} (hx:x≠0) (hy:y≠0) (h:squeeze x=squeeze y):x=y:=by
  rw [←unsqueeze_squeeze x hx,←unsqueeze_squeeze y hy,h]
theorem bulkGate_true (z x:ℤ) (η:ℤ→Bool) (h:bulkGate z x η=true):
    x≠0 ∧ x+z≠0 ∧ η (squeeze x)=true ∧ η (squeeze (x+z))=false:=by
  unfold bulkGate at h
  split_ifs at h with hc
  have hx:x≠0:=fun he=>hc (Or.inl he)
  have hy:x+z≠0:=fun he=>hc (Or.inr (by omega))
  refine ⟨hx,hy,?_⟩
  cases ha:η (squeeze x) <;> cases hb:η (squeeze (x+z)) <;> simp_all
theorem acceptedBulkOccupation (z x r:ℤ) (hz:z≠0) (η:ℤ→Bool) (hg:bulkGate z x η=true):
    palmOccupation (bulkUpdate z x η) r=
      if r=x then false else if r=x+z then true else palmOccupation η r:=by
  obtain ⟨hx,hy,ha,hb⟩:=bulkGate_true z x η hg
  by_cases hr:r=0
  · subst r; simp [palmOccupation,Ne.symm hx,Ne.symm hy]
  · unfold palmOccupation bulkUpdate
    rw [if_neg hr]
    simp only [hg,ite_true]
    by_cases h1:r=x
    · subst r; simp [hb]
    · by_cases h2:r=x+z
      · subst r; simp [ha,h1]
      · have hn1:squeeze r≠squeeze x:=fun he=>h1 (squeeze_injective_nonzero hr hx he)
        have hn2:squeeze r≠squeeze (x+z):=fun he=>h2 (squeeze_injective_nonzero hr hy he)
        simp [h1,h2,hr,Equiv.swap_apply_of_ne_of_ne hn1 hn2]
theorem actualAcceptedBulkLabUpdate (X z x r:ℤ) (hz:z≠0) (η:Site→Bool)
    (hg:asepFiniteRangeArrowGate (lineSite z,some (lineSite x)) η=true):
    labOccupation X (lineConfig (asepFiniteRangeArrowUpdate (lineSite z,some (lineSite x)) η)) r=
      if r=X+x then false else if r=X+x+z then true else labOccupation X (lineConfig η) r:=by
  rw [bulkGate_line] at hg
  rw [bulk_update_line]
  unfold labOccupation
  rw [acceptedBulkOccupation z x (r-X) hz (lineConfig η) hg]
  have h1:r-X=x↔r=X+x:=by omega
  have h2:r-X=x+z↔r=X+x+z:=by omega
  simp only [h1,h2]
#print axioms squeeze_injective_nonzero
#print axioms bulkGate_true
#print axioms acceptedBulkOccupation
#print axioms actualAcceptedBulkLabUpdate
end
end ASEP1D
