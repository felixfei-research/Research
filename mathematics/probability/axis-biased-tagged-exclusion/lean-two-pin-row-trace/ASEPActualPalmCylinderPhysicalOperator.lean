import ASEPActualPalmCylinderCoefficientAdjoint
import ASEPActualPalmCylinderInjective
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualCylinderEvalSub (ρ s:ℝ) (V:Finset Site) (u v:Finset Site→ℂ) (η:Site→Bool):
    actualCylinderEval ρ s V (fun B=>u B-v B) η=actualCylinderEval ρ s V u η-actualCylinderEval ρ s V v η:=by
  unfold actualCylinderEval
  simp_rw [sub_mul,Finset.sum_sub_distrib]

theorem actualOccupiedCylinderOperatorEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (a:Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (insert a V) (actualOccupiedBlock ρ a g) η=
      (actualBulkOccupancy (η a):ℂ)*actualCylinderEval ρ s V g η:=by
  dsimp only
  unfold actualOccupiedBlock
  rw [actualCylinderEvalSub,←actualCylinderEvalEnlarge _ _ V (insert a V) (Finset.subset_insert _ _) g hG,
    actualVacancyCylinderOperatorEval ρ hρ hρ1 V a g hG η]
  ring

def actualCylinderPermutationDifference (e:Site≃Site) (g:Finset Site→ℂ):Finset Site→ℂ:=fun B=>actualCloudPermutation e g B-g B

theorem actualCylinderPermutationDifferenceSupport (V:Finset Site) (e:Site≃Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆V∪V.map e.toEmbedding→actualCylinderPermutationDifference e g B=0:=by
  intro B hB
  unfold actualCylinderPermutationDifference
  rw [actualCylinderPermutationSupport V e g hG B (fun h=>hB (h.trans Finset.subset_union_right)),
    hG B (fun h=>hB (h.trans Finset.subset_union_left)),sub_self]

theorem actualCylinderPermutationDifferenceEval (ρ s:ℝ) (V:Finset Site) (e:Site≃Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    actualCylinderEval ρ s (V∪V.map e.toEmbedding) (actualCylinderPermutationDifference e g) η=
      actualCylinderEval ρ s V g (η∘e)-actualCylinderEval ρ s V g η:=by
  unfold actualCylinderPermutationDifference
  rw [actualCylinderEvalSub,
    ←actualCylinderEvalEnlarge ρ s (V.map e.toEmbedding) (V∪V.map e.toEmbedding) Finset.subset_union_right _ (actualCylinderPermutationSupport V e g hG),
    ←actualCylinderEvalEnlarge ρ s V (V∪V.map e.toEmbedding) Finset.subset_union_left g hG,
    actualCylinderPermutationEval]

theorem actualBulkDirectedRateOperatorEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (a b:Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (insert a (insert b V)) (actualBulkDirectedRateBlock ρ a b g) η=
      (actualBulkOccupancy (η a):ℂ)*(1-(actualBulkOccupancy (η b):ℂ))*actualCylinderEval ρ s V g η:=by
  dsimp only
  unfold actualBulkDirectedRateBlock
  rw [actualOccupiedCylinderOperatorEval ρ hρ hρ1 (insert b V) a _ (actualVacancyCylinderSupport ρ V b g hG),
    actualVacancyCylinderOperatorEval ρ hρ hρ1 V b g hG]
  ring

def actualBulkMarkCylinderSupport (V:Finset Site) (a b:Site):Finset Site:=
  insert a (insert b (V∪V.map (Equiv.swap a b).toEmbedding))

theorem actualBulkDirectedMarkCylinderSupport (ρ:ℝ) (V:Finset Site) (a b:Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆actualBulkMarkCylinderSupport V a b→actualBulkDirectedMarkOperator ρ a b g B=0:=
  actualBulkDirectedRateSupport ρ a b _ _ (actualCylinderPermutationDifferenceSupport V (Equiv.swap a b) g hG)

theorem actualBulkDirectedMarkCylinderEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (a b:Site)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (actualBulkMarkCylinderSupport V a b) (actualBulkDirectedMarkOperator ρ a b g) η=
      (actualBulkOccupancy (η a):ℂ)*(1-(actualBulkOccupancy (η b):ℂ))*
      (actualCylinderEval ρ s V g (η∘Equiv.swap a b)-actualCylinderEval ρ s V g η):=by
  dsimp only
  unfold actualBulkMarkCylinderSupport actualBulkDirectedMarkOperator
  change actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) (insert a (insert b (V∪V.map (Equiv.swap a b).toEmbedding))) (actualBulkDirectedRateBlock ρ a b (actualCylinderPermutationDifference (Equiv.swap a b) g)) η=_
  rw [actualBulkDirectedRateOperatorEval ρ hρ hρ1 _ a b _ (actualCylinderPermutationDifferenceSupport V (Equiv.swap a b) g hG),
    actualCylinderPermutationDifferenceEval ρ _ V (Equiv.swap a b) g hG]

def actualTagMarkCylinderSupport (V:Finset Site) (j:TaggedShiftKind):Finset Site:=
  insert (squeezeSite (actualPalmDirection j)) (actualPalmTagSupport V j)

theorem actualPalmTaggedMarkCylinderSupport (ρ:ℝ) (V:Finset Site) (j:TaggedShiftKind) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆actualTagMarkCylinderSupport V j→actualPalmTaggedMarkOperator ρ j g B=0:=
  actualVacancyCylinderSupport ρ _ _ _ (actualPalmTagSupportExact V g hG j)

theorem actualPalmTaggedMarkCylinderEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (j:TaggedShiftKind)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    let s:=Real.sqrt (ρ*(1-ρ))
    actualCylinderEval ρ s (actualTagMarkCylinderSupport V j) (actualPalmTaggedMarkOperator ρ j g) η=
      (1-(actualBulkOccupancy (η (squeezeSite (actualPalmDirection j))):ℂ))*
      (actualCylinderEval ρ s V g (η∘actualPalmSiteEquiv j)-actualCylinderEval ρ s V g η):=by
  dsimp only
  unfold actualTagMarkCylinderSupport actualPalmTaggedMarkOperator
  rw [actualVacancyCylinderOperatorEval ρ hρ hρ1 _ _ _ (actualPalmTagSupportExact V g hG j),
    actualPalmTaggedDifferenceEval ρ _ V j g hG]

#print axioms actualOccupiedCylinderOperatorEval
#print axioms actualBulkDirectedMarkCylinderEval
#print axioms actualPalmTaggedMarkCylinderEval
end
end ASEPTwoPin
