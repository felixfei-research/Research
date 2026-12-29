import ASEPFiniteRangeActualTagPermutation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

def asepFiniteRangePalmEquiv (z:Site):Site≃Site:=
  if hz:z≠0 then asepFiniteRangePalmTagEquiv z hz else Equiv.refl _

theorem asepFiniteRangePalmEquivNeg (z:Site):
    asepFiniteRangePalmEquiv (-z)=(asepFiniteRangePalmEquiv z).symm:=by
  by_cases hz:z=0
  · subst z;simp [asepFiniteRangePalmEquiv]
  · unfold asepFiniteRangePalmEquiv
    rw [dif_pos hz,dif_pos (neg_ne_zero.mpr hz)]
    apply Equiv.ext;intro x;rfl

theorem asepFiniteRangePalmEquivLanding (z:Site) (hz:z≠0):
    asepFiniteRangePalmEquiv z (squeezeSite (-z))=squeezeSite z:=by
  unfold asepFiniteRangePalmEquiv
  rw [dif_pos hz]
  exact asepFiniteRangePalmTagLanding z hz

theorem asepFiniteRangePalmEquivNearest (i:Fin 4):
    asepFiniteRangePalmEquiv (asepFiniteRangeDirection i)=actualPalmSiteEquiv (actualNearestTagKind i):=by
  unfold asepFiniteRangePalmEquiv
  rw [dif_pos (show asepFiniteRangeDirection i≠0 by fin_cases i <;> decide)]
  exact asepFiniteRangePalmNearestTagEquiv i

def asepFiniteRangeTagMark (ρ:ℝ) (z:Site) (g:Finset Site→ℂ):Finset Site→ℂ:=
  actualVacancyBlock ρ (squeezeSite z) (actualCylinderPermutationDifference (asepFiniteRangePalmEquiv z) g)

def asepFiniteRangeTagSupport (V:Finset Site) (z:Site):Finset Site:=
  insert (squeezeSite z) (V∪V.map (asepFiniteRangePalmEquiv z).toEmbedding)

theorem asepFiniteRangeTagMarkSupport (ρ:ℝ) (V:Finset Site) (z:Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆asepFiniteRangeTagSupport V z→asepFiniteRangeTagMark ρ z g B=0:=
  actualVacancyCylinderSupport ρ _ _ _ (actualCylinderPermutationDifferenceSupport V (asepFiniteRangePalmEquiv z) g hG)

theorem asepFiniteRangeTagMarkCylinderEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (z:Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (asepFiniteRangeTagSupport V z) (asepFiniteRangeTagMark ρ z g) η=
      (1-(actualBulkOccupancy (η (squeezeSite z)):ℂ))*
      (actualCylinderEval ρ s V g (η∘asepFiniteRangePalmEquiv z)-actualCylinderEval ρ s V g η):=by
  dsimp only
  unfold asepFiniteRangeTagSupport asepFiniteRangeTagMark
  rw [actualVacancyCylinderOperatorEval ρ hρ hρ1 _ _ _ (actualCylinderPermutationDifferenceSupport V _ g hG),
    actualCylinderPermutationDifferenceEval ρ _ V _ g hG]

theorem asepFiniteRangeTagNearestExact (ρ:ℝ) (i:Fin 4) (g:Finset Site→ℂ):
    asepFiniteRangeTagMark ρ (asepFiniteRangeDirection i) g=actualPalmTaggedMarkOperator ρ (actualNearestTagKind i) g:=by
  unfold asepFiniteRangeTagMark actualPalmTaggedMarkOperator
  rw [asepFiniteRangePalmEquivNearest]
  congr 1
  funext B
  exact (actualPalmTaggedDifferenceExact _ _ _).symm

#print axioms asepFiniteRangePalmEquiv
#print axioms asepFiniteRangePalmEquivNeg
#print axioms asepFiniteRangePalmEquivLanding
#print axioms asepFiniteRangePalmEquivNearest
#print axioms asepFiniteRangeTagMark
#print axioms asepFiniteRangeTagSupport
#print axioms asepFiniteRangeTagMarkSupport
#print axioms asepFiniteRangeTagMarkCylinderEval
#print axioms asepFiniteRangeTagNearestExact
end
end ASEPTwoPin
