import ASEPFiniteRangeBulkArrowSwapDifference
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1500000

theorem asepFiniteRangePhysicalExchangeCoeffIdentity (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (z:Site) (hz:z≠0) (x:Site)
    (hx:x≠0) (hy:x+z≠0) (B:Finset Site):
    g (swapSet (squeezeSite x) (squeezeSite (x+z)) B)-g B=
      actualPalmBulkSiteOperator ρ z x g B-actualPalmBulkSiteOperator ρ z x g (swapSet (squeezeSite x) (squeezeSite (x+z)) B):=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  let e:=Equiv.swap (squeezeSite x) (squeezeSite (x+z))
  let U:=actualPalmBulkSiteCylinderSupport V z x
  let d:=actualPalmBulkSiteOperator ρ z x g
  have hd:∀B,¬B⊆U→d B=0:=actualPalmBulkSiteOperatorSupport ρ V z x g hG
  have he:∀η,actualCylinderEval ρ s U d η=F (asepFiniteRangeArrowUpdate (z,some x) η)-F η:=by
    intro η
    rw [asepFiniteRangeArrowBulkUpdateIncrement,actualPalmBulkSiteOperatorEval ρ hρ hρ1 V z x g hG]
  let d' := actualCloudPermutation e d
  let g' := actualCloudPermutation e g
  have hd':∀B,¬B⊆U.map e.toEmbedding→d' B=0:=actualCylinderPermutationSupport U e d hd
  have hg':∀B,¬B⊆V.map e.toEmbedding→g' B=0:=actualCylinderPermutationSupport V e g hG
  have hds:∀B,¬B⊆U∪U.map e.toEmbedding→(fun C=>d C-d' C) B=0:=by
    intro C hC
    change d C-d' C=0
    rw [hd C (fun h=>hC (h.trans Finset.subset_union_left)),hd' C (fun h=>hC (h.trans Finset.subset_union_right)),sub_self]
  have hgs:∀B,¬B⊆V∪V.map e.toEmbedding→(fun C=>g' C-g C) B=0:=by
    intro C hC
    change g' C-g C=0
    rw [hg' C (fun h=>hC (h.trans Finset.subset_union_right)),hG C (fun h=>hC (h.trans Finset.subset_union_left)),sub_self]
  have heq: (fun C=>g' C-g C)=(fun C=>d C-d' C):=by
    apply actualPalmCylinderCoeffUnique ρ hρ hρ1 (V∪V.map e.toEmbedding) (U∪U.map e.toEmbedding) _ _ hgs hds
    funext η
    have hsub (W:Finset Site) (f h:Finset Site→ℂ):
        actualCylinderEval ρ s W (fun B=>f B-h B) η=actualCylinderEval ρ s W f η-actualCylinderEval ρ s W h η:=by
      unfold actualCylinderEval
      simp_rw [sub_mul,Finset.sum_sub_distrib]
    rw [hsub,hsub,←actualCylinderEvalEnlarge ρ s (V.map e.toEmbedding) _ Finset.subset_union_right g' hg',
      ←actualCylinderEvalEnlarge ρ s V _ Finset.subset_union_left g hG,
      ←actualCylinderEvalEnlarge ρ s U _ Finset.subset_union_left d hd,
      ←actualCylinderEvalEnlarge ρ s (U.map e.toEmbedding) _ Finset.subset_union_right d' hd']
    rw [actualCylinderPermutationEval ρ s V e g η,actualCylinderPermutationEval ρ s U e d η,he η,he (η∘e)]
    exact asepFiniteRangeBulkArrowSwapDifference F z hz x hx hy η
  exact congrFun heq B

#print axioms asepFiniteRangePhysicalExchangeCoeffIdentity
end
end ASEPTwoPin
