import ASEPActualPalmPureAnchorPreserve
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualPureSkewConnectorOutside (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (B:Finset Site) (a b:Site) (ha:a∉V∪B) (hb:b∉V∪B):
    actualPureSkewConnector ρ a b g B=0:=by
  have haV:a∉V:=fun h=>ha (Finset.mem_union_left _ h)
  have hbV:b∉V:=fun h=>hb (Finset.mem_union_left _ h)
  have haB:a∉B:=fun h=>ha (Finset.mem_union_right _ h)
  have hbB:b∉B:=fun h=>hb (Finset.mem_union_right _ h)
  unfold actualPureSkewConnector
  rw [actualBulkSwapOutside V a b haV hbV g hG,actualVacancyBlock_empty ρ b g B hbB,
    actualVacancyBlock_empty ρ a g B haB,
    hG _ (fun h=>hbV (h (Finset.mem_insert_self _ _))),
    hG _ (fun h=>haV (h (Finset.mem_insert_self _ _)))]
  ring

theorem actualPureSkewConnectorReverse (ρ:ℝ) (a b:Site) (g:Finset Site→ℂ) (B:Finset Site):
    actualPureSkewConnector ρ b a g B= -actualPureSkewConnector ρ a b g B:=by
  unfold actualPureSkewConnector
  rw [Equiv.swap_comm b a]
  ring

theorem actualPureSkewHomogeneousSummable (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (B:Finset Site) (z:Site):Summable (fun a:Site=>actualPureSkewConnector ρ a (a+z) g B):=by
  let R:=V∪B
  let X:=R∪R.image (fun b=>b-z)
  apply summable_of_ne_finset_zero (s:=X)
  intro a ha
  have h1:a∉R:=fun h=>ha (Finset.mem_union_left _ h)
  have h2:a+z∉R:=by
    intro h
    apply ha
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a+z,h,by simp⟩)
  exact actualPureSkewConnectorOutside ρ V g hG B a (a+z) h1 h2

theorem actualPalmHorizontalPureSkewBulkExact (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (B:Finset Site):
    (∑'x:Site,actualPalmBulkPureSkew ρ (1,0) x g B)=
      (∑'a:Site,actualPureSkewConnector ρ a (a+(1,0)) g B)-actualPureSkewConnector ρ (-1,0) (0,0) g B:=by
  let E:=fun a b=>actualPureSkewConnector ρ a b g B
  change (∑'x:Site,actualDegreeOneUnsqueezedEdge E (1,0) x)=_
  rw [←actualDegreeOneSqueezedUnsqueezedSum]
  have h:∀a:Site,actualDegreeOneSqueezedEdge E (1,0) a=
    E a (a+(1,0))-(if a=(-1,0) then E a (a+(1,0)) else 0):=by
    rintro ⟨x,y⟩
    rw [actualDegreeOneSqueezedEast]
    by_cases hh:y=0∧x= -1
    · obtain ⟨rfl,rfl⟩:=hh;simp
    · have hh':(x,y)≠((-1,0):Site):=by intro he;apply hh;exact ⟨congrArg Prod.snd he,congrArg Prod.fst he⟩
      simp [hh,hh']
  simp_rw [h]
  have hsingle:Summable (fun a:Site=>if a=(-1,0) then E a (a+(1,0)) else 0):=
    summable_of_ne_finset_zero (s:={((-1,0):Site)}) (fun a ha=>if_neg (by simpa using ha))
  rw [(actualPureSkewHomogeneousSummable ρ V g hG B (1,0)).tsum_sub hsingle,
    tsum_eq_single ((-1,0):Site) (fun a ha=>if_neg ha)]
  simp [E]

theorem actualPalmHorizontalCylinderSkewDecomposition (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0) (B:Finset Site):
    actualPalmDirectionGenerator ρ V .horizontalForward g B-actualPalmDirectionGenerator ρ V .horizontalReverse g B=
      (∑'a:Site,actualPureSkewConnector ρ a (a+(1,0)) g B)+actualPalmRemovedConnectorAnchor ρ .horizontalForward g B:=by
  rw [←show actualPalmReverseTagKind .horizontalForward=.horizontalReverse from rfl,actualPalmDirectionPureSkewExact ρ V _ g hG B]
  change (∑'x:Site,actualPalmBulkPureSkew ρ (1,0) x g B)+actualPalmTagPureSkew ρ .horizontalForward g B=_
  rw [actualPalmHorizontalPureSkewBulkExact ρ V g hG B]
  unfold actualPalmRemovedConnectorAnchor
  have ha:squeezeSite (-actualPalmDirection .horizontalForward)=((-1,0):Site):=by norm_num [actualPalmDirection,squeezeSite]
  have hb:squeezeSite (actualPalmDirection .horizontalForward)=((0,0):Site):=by norm_num [actualPalmDirection,squeezeSite]
  rw [ha,hb]
  ring

#print axioms actualPalmHorizontalCylinderSkewDecomposition
#print axioms actualPureSkewConnectorOutside
#print axioms actualPureSkewConnectorReverse
#print axioms actualPalmHorizontalPureSkewBulkExact
end
end ASEPTwoPin
