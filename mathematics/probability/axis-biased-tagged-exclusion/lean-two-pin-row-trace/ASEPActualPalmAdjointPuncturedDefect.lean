import ASEPActualPalmBulkCoefficientAdjoint
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmVacancyResidual (ρ:ℝ) (u:Finset Site→ℂ) (B:Finset Site) (x:Site):ℂ:=
  if x=0 then 0 else actualVacancyBlock ρ (squeezeSite x) u B-(1-(ρ:ℂ))*u B

theorem actualPalmVacancyResidualOutside (ρ:ℝ) (V:Finset Site) (u:Finset Site→ℂ) (hU:∀B,¬B⊆V→u B=0)
    (B:Finset Site) (x:Site) (hx:x∉(V∪B).image unSqueezeSite):
    actualPalmVacancyResidual ρ u B x=0:=by
  unfold actualPalmVacancyResidual
  split_ifs with h
  · rfl
  · have ha:squeezeSite x∉V∪B:=fun hh=>hx (Finset.mem_image.mpr ⟨squeezeSite x,hh,unSqueeze_squeeze x h⟩)
    have hV:squeezeSite x∉V:=fun h'=>ha (Finset.mem_union_left _ h')
    have hB:squeezeSite x∉B:=fun h'=>ha (Finset.mem_union_right _ h')
    rw [actualVacancyBlock_empty ρ _ u B hB,hU _ (fun h'=>hV (h' (Finset.mem_insert_self _ _)))]
    simp

theorem actualPalmVacancyResidualSummable (ρ:ℝ) (V:Finset Site) (u:Finset Site→ℂ) (hU:∀B,¬B⊆V→u B=0) (B:Finset Site):
    Summable (actualPalmVacancyResidual ρ u B):=
  summable_of_ne_finset_zero (s:=(V∪B).image unSqueezeSite) (actualPalmVacancyResidualOutside ρ V u hU B)

def actualPalmBulkSiteAdjointDefect (ρ:ℝ) (z x:Site) (u:Finset Site→ℂ) (B:Finset Site):ℂ:=
  if x=0 ∨ x= -z then 0 else actualVacancyBlock ρ (squeezeSite x) u B-actualVacancyBlock ρ (squeezeSite (x+z)) u B

theorem actualPalmBulkSiteAdjointDefectResidual (ρ:ℝ) (z x:Site) (u:Finset Site→ℂ) (B:Finset Site):
    actualPalmBulkSiteAdjointDefect ρ z x u B= -actualPuncturedDifference z (actualPalmVacancyResidual ρ u B) x:=by
  unfold actualPalmBulkSiteAdjointDefect actualPuncturedDifference
  split_ifs with h
  · simp
  · have hx:x≠0:=fun h'=>h (Or.inl h')
    have hy:x+z≠0:=fun h'=>h (Or.inr (eq_neg_of_add_eq_zero_left h'))
    simp [actualPalmVacancyResidual,hx,hy]

theorem actualPalmDirectionAdjointDefectCancel (ρ:ℝ) (z:Site) (hz:z≠0) (V:Finset Site) (u:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (B:Finset Site):
    (∑'x:Site,actualPalmBulkSiteAdjointDefect ρ z x u B)+
      (actualVacancyBlock ρ (squeezeSite (-z)) u B-actualVacancyBlock ρ (squeezeSite z) u B)=0:=by
  simp_rw [actualPalmBulkSiteAdjointDefectResidual]
  rw [tsum_neg,actualPuncturedDivergence z hz _ (actualPalmVacancyResidualSummable ρ V u hU B) (by simp [actualPalmVacancyResidual])]
  simp [actualPalmVacancyResidual,hz,neg_ne_zero.mpr hz]

theorem actualPalmBulkAdjointDefectSupport (ρ:ℝ) (z x:Site) (V W:Finset Site) (u:Finset Site→ℂ)
    (hU:∀B,¬B⊆V→u B=0) (hX:x∉actualPalmBulkAffectedSites (V∪W) z) (B:Finset Site) (hB:B⊆W):
    actualPalmBulkSiteAdjointDefect ρ z x u B=0:=by
  unfold actualPalmBulkSiteAdjointDefect
  split_ifs with h
  · rfl
  · have hx:x≠0:=fun h'=>h (Or.inl h')
    have hy:x+z≠0:=fun h'=>h (Or.inr (eq_neg_of_add_eq_zero_left h'))
    obtain ⟨hax,hbx⟩:=actualPalmBulkOutsideAffected (V∪W) z x hx hy hX
    have haV:squeezeSite x∉V:=fun h'=>hax (Finset.mem_union_left _ h')
    have hbV:squeezeSite (x+z)∉V:=fun h'=>hbx (Finset.mem_union_left _ h')
    have haB:squeezeSite x∉B:=fun h'=>hax (Finset.mem_union_right _ (hB h'))
    have hbB:squeezeSite (x+z)∉B:=fun h'=>hbx (Finset.mem_union_right _ (hB h'))
    rw [actualVacancyBlock_empty ρ _ u B haB,actualVacancyBlock_empty ρ _ u B hbB,
      hU _ (fun h'=>haV (h' (Finset.mem_insert_self _ _))),hU _ (fun h'=>hbV (h' (Finset.mem_insert_self _ _)))]
    ring

#print axioms actualPalmVacancyResidualSummable
#print axioms actualPalmDirectionAdjointDefectCancel
#print axioms actualPalmBulkAdjointDefectSupport
end
end ASEPTwoPin
