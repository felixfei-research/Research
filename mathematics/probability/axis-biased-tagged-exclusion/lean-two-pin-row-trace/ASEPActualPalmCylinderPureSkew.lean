import ASEPActualPalmDirectionalPureSkew
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmDirectionPureSkewExact (ρ:ℝ) (V:Finset Site) (j:TaggedShiftKind)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (B:Finset Site):
    actualPalmDirectionGenerator ρ V j g B-actualPalmDirectionGenerator ρ V (actualPalmReverseTagKind j) g B=
      (∑'x:Site,actualPalmBulkPureSkew ρ (actualPalmDirection j) x g B)+actualPalmTagPureSkew ρ j g B:=by
  let z:=actualPalmDirection j
  let F:=fun x:Site=>actualPalmBulkSiteOperator ρ z x g B
  let R:=fun x:Site=>actualPalmBulkSiteOperator ρ (-z) x g B
  let P:=fun x:Site=>actualPalmBulkPureSkew ρ z x g B
  let D:=fun x:Site=>actualPalmBulkSiteAdjointDefect ρ z x g B
  have hf:Summable F:=summable_of_ne_finset_zero (s:=actualPalmBulkAffectedSites V z)
    (fun x hx=>by unfold F;rw [actualPalmBulkSiteOperatorOutside ρ V _ _ g hG hx];rfl)
  have hr:Summable R:=summable_of_ne_finset_zero (s:=actualPalmBulkAffectedSites V (-z))
    (fun x hx=>by unfold R;rw [actualPalmBulkSiteOperatorOutside ρ V _ _ g hG hx];rfl)
  have hr':Summable (fun x:Site=>R (x+z)):= (Equiv.addRight z).summable_iff.mpr hr
  have hd:Summable D:=summable_of_ne_finset_zero (s:=actualPalmBulkAffectedSites (V∪B) z)
    (fun x hx=>actualPalmBulkAdjointDefectSupport ρ z x V B g hG hx B (Finset.Subset.refl _))
  have hsplit:∀x,F x-R (x+z)=P x+D x:=fun x=>actualPalmBulkSiteSkewSplit ρ z (actualPalmDirection_nonzero j) x g B
  have hp:Summable P:=by
    have h: P=fun x=>F x-R (x+z)-D x:=by funext x;linear_combination -(hsplit x)
    rw [h];exact (hf.sub hr').sub hd
  have he:(∑'x,F x)-(∑'x,R x)=(∑'x,P x)+(∑'x,D x):=by
    rw [←(Equiv.addRight z).tsum_eq R]
    change (∑'x,F x)-(∑'x,R (x+z))=_
    rw [←hf.tsum_sub hr']
    simp_rw [hsplit]
    exact hp.tsum_add hd
  have hc:(∑'x,D x)+(actualVacancyBlock ρ (squeezeSite (-z)) g B-actualVacancyBlock ρ (squeezeSite z) g B)=0:=
    actualPalmDirectionAdjointDefectCancel ρ z (actualPalmDirection_nonzero j) V g hG B
  unfold actualPalmDirectionGenerator
  rw [actualPalmReverseTagDirection]
  change (∑x∈actualPalmBulkAffectedSites V z,F x)+actualPalmTaggedMarkOperator ρ j g B-
    ((∑x∈actualPalmBulkAffectedSites V (-z),R x)+actualPalmTaggedMarkOperator ρ (actualPalmReverseTagKind j) g B)=_
  rw [←tsum_eq_sum (L:=SummationFilter.unconditional Site) (f:=F) (s:=actualPalmBulkAffectedSites V z)
      (fun x hx=>by unfold F;rw [actualPalmBulkSiteOperatorOutside ρ V _ _ g hG hx];rfl),
      ←tsum_eq_sum (L:=SummationFilter.unconditional Site) (f:=R) (s:=actualPalmBulkAffectedSites V (-z))
      (fun x hx=>by unfold R;rw [actualPalmBulkSiteOperatorOutside ρ V _ _ g hG hx];rfl)]
  change _=(∑'x,P x)+actualPalmTagPureSkew ρ j g B
  have ht:=actualPalmTagSkewSplit ρ j g B
  change _=_+(actualVacancyBlock ρ (squeezeSite (-z)) g B-actualVacancyBlock ρ (squeezeSite z) g B) at ht
  linear_combination he+hc+ht

theorem actualPalmCylinderSkewExact (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (B:Finset Site):
    actualPalmCylinderGenerator ρ p V g B-actualPalmCylinderReflectedGenerator ρ p V g B=
      ∑i:Fin 4,(p i:ℂ)*((∑'x:Site,actualPalmBulkPureSkew ρ (actualPalmDirection (actualNearestTagKind i)) x g B)+
        actualPalmTagPureSkew ρ (actualNearestTagKind i) g B):=by
  unfold actualPalmCylinderGenerator actualPalmCylinderReflectedGenerator
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_sub,actualPalmDirectionPureSkewExact ρ V _ g hG B]

#print axioms actualPalmDirectionPureSkewExact
#print axioms actualPalmCylinderSkewExact
end
end ASEPTwoPin
