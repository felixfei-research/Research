import ASEPActualPalmPhysicalArrowEnergySum
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical
set_option maxHeartbeats 1500000
theorem actualPalmPhysicalExchangeSumArrowBound (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (i:Fin 4) (x:Site)
    (hx:x≠0) (hy:x+actualPalmDirection (actualNearestTagKind i)≠0) (T:Finset (Finset Site)):
    let s:=Real.sqrt (ρ*(1-ρ))
    let F:=actualCylinderEval ρ s V g
    let D:=actualPalmSupArrowDifference V F (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,some x)
    (∑B∈T,‖g (swapSet (squeezeSite x) (squeezeSite (x+actualPalmDirection (actualNearestTagKind i))) B)-g B‖^2)≤
      4*‖actualPalmSupClosureL2Map ρ hρ hρ1 D‖^2:=by
  let s:=Real.sqrt (ρ*(1-ρ))
  let F:=actualCylinderEval ρ s V g
  let e:=Equiv.swap (squeezeSite x) (squeezeSite (x+actualPalmDirection (actualNearestTagKind i)))
  let D:=actualPalmSupArrowDifference V F (actualPalmCylinderEvalObservableSupport ρ s V g) _
      (actualPalmCylinderUniformBoundEval ρ s V g) (i,some x)
  let U:=actualPalmArrowUpdateSupport V (i,some x)
  let dF:=fun η=>F (actualPalmArrowUpdate (i,some x) η)-F η
  have hdF:actualPalmObservableSupport U dF:=by
    intro η ξ he
    have h1:F (actualPalmArrowUpdate (i,some x) η)=F (actualPalmArrowUpdate (i,some x) ξ):=
      actualPalmArrowUpdateSupportCorrect V (i,some x) F (actualPalmCylinderEvalObservableSupport ρ s V g) η ξ he
    have h2: F η=F ξ:=actualPalmCylinderEvalObservableSupport ρ s V g η ξ (fun z hz=>he z (Finset.mem_union_left _ hz))
    change _ - _ = _ - _
    rw [h1,h2]
  obtain ⟨d,hd,_,he⟩:=actualPalmBoundedCylinderRepresentation ρ hρ hρ1 (D:ActualPalmBoundedObservable) U hdF
  have hD:D=actualPalmSupCylinderClosedVector ρ s U d:=by apply Subtype.ext;apply lp.ext;exact he
  have hJ:actualPalmSupClosureL2Map ρ hρ hρ1 D=actualPalmCylinderLp U d hd:=by
    rw [hD,actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 U d hd]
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
    rw [actualCylinderPermutationEval ρ s V e g η,actualCylinderPermutationEval ρ s U e d η,←congrFun he η,←congrFun he (η∘e)]
    exact actualPalmBulkArrowSwapDifference F i x hx hy η
  have hsum: (∑B∈T,‖g' B-g B‖^2)≤‖actualPalmCylinderLp _ _ hgs‖^2:=by
    rw [actualPalmCylinderLpNormSq]
    unfold actualCylinderCoefficientNormSq
    exact Summable.sum_le_tsum _ (fun _ _=>sq_nonneg _) (by
      apply summable_of_ne_finset_zero (s:=(V∪V.map e.toEmbedding).powerset)
      intro B hB
      change ‖g' B-g B‖^2=0
      have hz:g' B-g B=0:=hgs B (fun h=>hB (Finset.mem_powerset.mpr h))
      rw [hz,norm_zero];norm_num)
  have hLp:actualPalmCylinderLp _ _ hgs=actualPalmCylinderLp U d hd-actualPalmCylinderLp _ d' hd':=by
    apply lp.ext;exact heq
  have hnorm:‖actualPalmCylinderLp _ _ hgs‖≤2*‖actualPalmCylinderLp U d hd‖:=by
    rw [hLp]
    exact (norm_sub_le _ _).trans (by rw [actualPalmCylinderLpPermutationNorm e U d hd];ring_nf;exact le_rfl)
  have hsq:=pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  dsimp only
  change (∑B∈T,‖g' B-g B‖^2)≤4*‖actualPalmSupClosureL2Map ρ hρ hρ1 D‖^2
  rw [hJ]
  exact hsum.trans (hsq.trans_eq (by ring))

#print axioms actualPalmPhysicalExchangeSumArrowBound
end
end ASEPTwoPin
