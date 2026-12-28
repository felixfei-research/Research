import ASEPActualPalmCylinderAdjointDefectSum
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualBulkSwapOutside (V:Finset Site) (a b:Site) (ha:a∉V) (hb:b∉V)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):
    actualCloudPermutation (Equiv.swap a b) g=g:=by
  funext B
  unfold actualCloudPermutation
  rw [Equiv.symm_swap]
  change g (swapSet a b B)=g B
  by_cases h:B⊆V
  · rw [swapSet_fixed_of_both a b B (by have h1:a∉B:=fun h'=>ha (h h');have h2:b∉B:=fun h'=>hb (h h');simp [h1,h2])]
  · have hs:¬swapSet a b B⊆V:=by
      intro hs
      apply h
      have hm:swapSet a b (swapSet a b B)⊆swapSet a b V:=by
        intro x hx
        obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hx
        exact Finset.mem_map.mpr ⟨y,hs hy,rfl⟩
      rw [swapSet_inv,swapSet_fixed_of_both a b V (by simp [ha,hb])] at hm
      exact hm
    rw [hG _ h,hG _ hs]

theorem actualBulkDirectedMarkOutside (ρ:ℝ) (V:Finset Site) (a b:Site) (ha:a∉V) (hb:b∉V)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0):actualBulkDirectedMarkOperator ρ a b g=0:=by
  unfold actualBulkDirectedMarkOperator
  rw [actualBulkSwapOutside V a b ha hb g hG]
  funext B
  simp only [sub_self]
  unfold actualBulkDirectedRateBlock actualOccupiedBlock actualVacancyBlock
  simp [actualPinCreation,pinSlice]

def actualPalmBulkSiteOperator (ρ:ℝ) (z x:Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  if x=0 ∨ x= -z then 0 else actualBulkDirectedMarkOperator ρ (squeezeSite x) (squeezeSite (x+z)) g

theorem actualPalmBulkSiteOperatorOutside (ρ:ℝ) (V:Finset Site) (z x:Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (hX:x∉actualPalmBulkAffectedSites V z):actualPalmBulkSiteOperator ρ z x g=0:=by
  unfold actualPalmBulkSiteOperator
  split_ifs with h
  · rfl
  · have hx:x≠0:=fun he=>h (Or.inl he)
    have hy:x+z≠0:=fun he=>h (Or.inr (eq_neg_of_add_eq_zero_left he))
    obtain ⟨ha,hb⟩:=actualPalmBulkOutsideAffected V z x hx hy hX
    exact actualBulkDirectedMarkOutside ρ V _ _ ha hb g hG

theorem actualPalmBulkSiteOperatorAdjointExact (ρ:ℝ) (z:Site) (hz:z≠0) (x:Site) (V W:Finset Site) (u v:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hV:∀B,¬B⊆W→v B=0):
    actualCylinderCoefficientInner u (actualPalmBulkSiteOperator ρ z x v)=
      actualCylinderCoefficientInner (actualPalmBulkSiteOperator ρ (-z) (x+z) u) v+
      actualCylinderCoefficientInner (actualPalmBulkSiteAdjointDefect ρ z x u) v:=by
  unfold actualPalmBulkSiteOperator actualPalmBulkSiteAdjointDefect
  have he:x+z=0↔x= -z:=⟨eq_neg_of_add_eq_zero_left,fun h=>by simp [h]⟩
  have he':x+z= - -z↔x=0:=by simp
  simp only [he,he',or_comm]
  split_ifs with h
  · unfold actualCylinderCoefficientInner
    simp
  · have hx:x≠0:=fun he=>h (Or.inr he)
    have hy:x+z≠0:=fun he=>h (Or.inl (eq_neg_of_add_eq_zero_left he))
    have hab:squeezeSite x≠squeezeSite (x+z):=by
      intro he
      have he':x=x+z:=by simpa [unSqueeze_squeeze x hx,unSqueeze_squeeze (x+z) hy] using congrArg unSqueezeSite he
      exact hz (add_left_cancel (show x+z=x+0 by simpa using he'.symm))
    simp only [add_neg_cancel_right]
    exact actualBulkDirectedMarkAdjointDefect ρ _ _ hab V W u v hU hV

#print axioms actualBulkSwapOutside
#print axioms actualPalmBulkSiteOperatorOutside
#print axioms actualPalmBulkSiteOperatorAdjointExact
end
end ASEPTwoPin
