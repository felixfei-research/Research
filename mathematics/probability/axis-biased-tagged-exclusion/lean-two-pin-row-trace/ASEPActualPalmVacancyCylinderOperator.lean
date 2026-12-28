import ASEPActualPalmTrueCylinderEnergy
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualVacancyCylinderSupport (ρ:ℝ) (V:Finset Site) (a:Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆insert a V→actualVacancyBlock ρ a g B=0:=by
  intro B hB
  have hb:¬B⊆V:=fun h=>hB (h.trans (Finset.subset_insert _ _))
  by_cases h:a∈B
  · have he:¬B.erase a⊆V:=by
      intro h'
      apply hB
      rw [←Finset.insert_erase h]
      exact Finset.insert_subset_insert _ h'
    rw [actualVacancyBlock_occ ρ a g B h,hG _ hb,hG _ he]
    simp
  · have he:¬insert a B⊆V:=fun hh=>hb (fun b hb'=>hh (Finset.mem_insert_of_mem hb'))
    rw [actualVacancyBlock_empty ρ a g B h,hG _ hb,hG _ he]
    simp

theorem actualVacancyCylinderPairSlices (ρ:ℝ) (S:Finset Site) (a:Site) (ha:a∉S)
    (g:Finset Site→ℂ) (m:({z:Site//z∈S})→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    let c:=actualVacancySiteCoefficients S a g
    actualVacancySpectatorSlice ρ s (actualVacancySiteCoefficients S a (actualVacancyBlock ρ a g)) m false=
      actualVacancyLocalEmpty ρ s (actualVacancySpectatorSlice ρ s c m false) (actualVacancySpectatorSlice ρ s c m true) ∧
    actualVacancySpectatorSlice ρ s (actualVacancySiteCoefficients S a (actualVacancyBlock ρ a g)) m true=
      actualVacancyLocalOccupied ρ s (actualVacancySpectatorSlice ρ s c m false) (actualVacancySpectatorSlice ρ s c m true):=by
  dsimp only
  unfold actualVacancySpectatorSlice actualVacancyLocalEmpty actualVacancyLocalOccupied
  constructor
  · rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro k _
    have hB:a∉actualSpectatorMaskCloud S k:=fun h=>ha (actualSpectatorMaskCloud_subset S k h)
    simp only [actualVacancySiteCoefficients,Bool.false_eq_true,if_false,if_true]
    rw [actualVacancyBlock_empty ρ a g _ hB]
    ring
  · rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl;intro k _
    have hB:a∉actualSpectatorMaskCloud S k:=fun h=>ha (actualSpectatorMaskCloud_subset S k h)
    simp only [actualVacancySiteCoefficients,if_true,Bool.false_eq_true,if_false]
    rw [actualVacancyBlock_occ ρ a g _ (Finset.mem_insert_self _ _),Finset.erase_insert hB]
    ring

theorem actualVacancyCylinderOperatorEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (a:Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (insert a V) (actualVacancyBlock ρ a g) η=
      (1-(actualBulkOccupancy (η a):ℂ))*actualCylinderEval ρ s V g η:=by
  dsimp only
  let s:=Real.sqrt (ρ*(1-ρ))
  let S:=V.erase a
  have ha:a∉S:=by simp [S]
  have hVS:insert a S=insert a V:=by ext x;by_cases h:x=a <;> simp [S,h]
  have hV:V⊆insert a S:=by rw [hVS];exact Finset.subset_insert _ _
  rw [←hVS,actualVacancySpectatorEvalExact ρ s S a ha (actualVacancyBlock ρ a g),
    actualCylinderEvalEnlarge ρ s V (insert a S) hV g hG η,actualVacancySpectatorEvalExact ρ s S a ha g]
  obtain ⟨he,ho⟩:=actualVacancyCylinderPairSlices ρ S a ha g (fun x=>η x.val)
  rw [he,ho]
  symm
  exact actualVacancyPhysicalLocal ρ s (Real.sqrt_pos.mpr (mul_pos hρ (sub_pos.mpr hρ1)))
    (Real.sq_sqrt (mul_nonneg hρ.le (sub_nonneg.mpr hρ1.le))) _ _ _

#print axioms actualVacancyCylinderSupport
#print axioms actualVacancyCylinderPairSlices
#print axioms actualVacancyCylinderOperatorEval
end
end ASEPTwoPin
