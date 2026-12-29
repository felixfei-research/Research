import ASEPActualPalmEnergyFiniteSource
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualSingletonConstantCut (W:Finset Site) (B:Finset Site):ℂ:=if B.card=1∧B⊆W then 1 else 0

theorem actualSingletonConstantCutSupport (W:Finset Site):∀B,¬B⊆W→actualSingletonConstantCut W B=0:=by
  intro B h
  simp [actualSingletonConstantCut,h]

theorem actualSingletonConstantCutSwapDifferenceSupport (W:Finset Site) (a b:Site):
    ∀B, ¬B⊆{a,b}→actualCloudPermutation (Equiv.swap a b) (actualSingletonConstantCut W) B-actualSingletonConstantCut W B=0:=by
  intro B hB
  unfold actualCloudPermutation actualSingletonConstantCut
  rw [Equiv.symm_swap,Finset.card_map]
  by_cases h:B.card=1
  · obtain ⟨x,rfl⟩:=Finset.card_eq_one.mp h
    have hxa:x≠a:=by intro he;apply hB;subst x;simp
    have hxb:x≠b:=by intro he;apply hB;subst x;simp
    simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]
  · simp [h]

theorem actualSingletonConstantCutSwapDifferenceZero (W:Finset Site) (a b:Site) (ha:a∈W) (hb:b∈W):
    ∀B,actualCloudPermutation (Equiv.swap a b) (actualSingletonConstantCut W) B-actualSingletonConstantCut W B=0:=by
  intro B
  by_cases h:B.card=1
  · obtain ⟨x,rfl⟩:=Finset.card_eq_one.mp h
    by_cases hx:x=a
    · subst x;simp [actualCloudPermutation,actualSingletonConstantCut,ha,hb]
    · by_cases hy:x=b
      · subst x;simp [actualCloudPermutation,actualSingletonConstantCut,ha,hb]
      · simp [actualCloudPermutation,actualSingletonConstantCut,Equiv.swap_apply_of_ne_of_ne hx hy]
  · simp [actualCloudPermutation,actualSingletonConstantCut,h]

theorem actualSingletonConstantCutBulkZeroLocal (ρ:ℝ) (W V:Finset Site) (z x:Site)
    (hW:∀x∈actualPalmBulkAffectedSites V z,squeezeSite x∈W∧squeezeSite (x+z)∈W)
    (B:Finset Site) (hB:B⊆V) (hBn:B.Nonempty):
    actualPalmBulkSiteOperator ρ z x (actualSingletonConstantCut W) B=0:=by
  unfold actualPalmBulkSiteOperator
  split_ifs with he
  · rfl
  · by_cases hx:x∈actualPalmBulkAffectedSites V z
    · unfold actualBulkDirectedMarkOperator
      have hh:=actualSingletonConstantCutSwapDifferenceZero W _ _ (hW x hx).1 (hW x hx).2
      simp_rw [hh]
      simp [actualBulkDirectedRateBlock,actualOccupiedBlock,actualVacancyBlock,actualPinCreation,pinSlice]
    · obtain ⟨ha,hb⟩:=actualPalmBulkOutsideAffected V z x (fun H=>he (Or.inl H)) (fun H=>he (Or.inr (eq_neg_of_add_eq_zero_left H))) hx
      unfold actualBulkDirectedMarkOperator
      apply actualBulkDirectedRateSupport ρ _ _ {squeezeSite x,squeezeSite (x+z)} _
        (actualSingletonConstantCutSwapDifferenceSupport W _ _) B
      intro h
      obtain ⟨y,hy⟩:=hBn
      have hy':y∈({squeezeSite x,squeezeSite (x+z)}:Finset Site):=by simpa using h hy
      rcases Finset.mem_insert.mp hy' with hya|hyb
      · exact ha (hya ▸ hB hy)
      · exact hb ((Finset.mem_singleton.mp hyb) ▸ hB hy)

#print axioms actualSingletonConstantCutSupport
#print axioms actualSingletonConstantCutSwapDifferenceSupport
#print axioms actualSingletonConstantCutSwapDifferenceZero
#print axioms actualSingletonConstantCutBulkZeroLocal
end
end ASEPTwoPin
