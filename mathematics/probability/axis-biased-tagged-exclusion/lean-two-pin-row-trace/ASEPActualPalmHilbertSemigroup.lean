import ASEPActualPalmHilbertRangeSemigroup
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualPalmSupL2RangeDense (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    (actualPalmSupL2Range ρ hρ hρ1).topologicalClosure=⊤:=by
  rw [Submodule.topologicalClosure_eq_top_iff]
  apply le_antisymm _ bot_le
  intro f hf
  rw [Submodule.mem_bot]
  apply lp.ext
  funext B
  let g:Finset Site→ℂ:=fun A=>if A=B then 1 else 0
  have hG:∀A,¬A⊆B→g A=0:=by intro A hA;unfold g;rw [if_neg (by intro e;subst A;exact hA (Finset.Subset.refl B))]
  have hmem:actualPalmCylinderLp B g hG∈actualPalmSupL2Range ρ hρ hρ1:=
    ⟨actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) B g,actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 B g hG⟩
  have H:inner ℂ f (actualPalmCylinderLp B g hG)=0:=by
    rw [←inner_conj_symm,hf _ hmem];simp
  rw [lp.inner_eq_tsum] at H
  have he:∀A,inner ℂ (f A) ((actualPalmCylinderLp B g hG) A)=if A=B then star (f B) else 0:=by
    intro A
    change inner ℂ (f A) (g A)=_
    unfold g
    split_ifs with hAB
    · subst A;simp [RCLike.inner_apply]
    · simp
  simp_rw [he,tsum_ite_eq] at H
  exact star_eq_zero.mp H

theorem actualPalmSupL2RangeInclusionDense (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    DenseRange (actualPalmSupL2Range ρ hρ hρ1).subtypeL:=by
  intro x
  have h:closure (↑(actualPalmSupL2Range ρ hρ hρ1):Set GlobalCloudL2)=Set.univ:=by
    rw [←Submodule.topologicalClosure_coe,actualPalmSupL2RangeDense ρ hρ hρ1,Submodule.top_coe]
  have he:Set.range ((actualPalmSupL2Range ρ hρ hρ1).subtypeL)=↑(actualPalmSupL2Range ρ hρ hρ1):=by
    ext y;constructor
    · rintro ⟨z,rfl⟩;exact z.property
    · intro hy;exact ⟨⟨y,hy⟩,rfl⟩
  rw [he,h]
  exact Set.mem_univ x

def actualPalmHilbertRangeContinuous (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):actualPalmSupL2Range ρ hρ hρ1→L[ℂ]GlobalCloudL2:=
  (actualPalmSupL2Range ρ hρ hρ1).subtypeL.comp
    ((actualPalmHilbertRangeLinear ρ hρ hρ1 p hp t ht).mkContinuous 1
      (fun f=>by simpa only [one_mul] using actualPalmHilbertRangeStepContract ρ hρ hρ1 p hp t ht f))

def actualPalmHilbertSemigroup (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):GlobalCloudL2→L[ℂ]GlobalCloudL2:=
  (actualPalmHilbertRangeContinuous ρ hρ hρ1 p hp t ht).extend (actualPalmSupL2Range ρ hρ hρ1).subtypeL
    (actualPalmSupL2RangeInclusionDense ρ hρ hρ1) isometry_subtype_coe.isUniformInducing

theorem actualPalmHilbertSemigroupIntertwine (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure):
    actualPalmHilbertSemigroup ρ hρ hρ1 p hp t ht (actualPalmSupClosureL2Map ρ hρ hρ1 F)=
      actualPalmSupClosureL2Map ρ hρ hρ1 (actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht F):=by
  unfold actualPalmHilbertSemigroup
  change (actualPalmHilbertRangeContinuous ρ hρ hρ1 p hp t ht).extend _ _ _
    ((actualPalmSupL2Range ρ hρ hρ1).subtypeL (actualPalmSupL2RangeOf ρ hρ hρ1 F))=_
  rw [ContinuousLinearMap.extend_eq]
  exact congrArg Subtype.val (actualPalmHilbertRangeStepExact ρ hρ hρ1 p hp t ht F)

theorem actualPalmHilbertSemigroupContract (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (f:GlobalCloudL2):
    ‖actualPalmHilbertSemigroup ρ hρ hρ1 p hp t ht f‖≤‖f‖:=by
  refine (actualPalmSupL2RangeInclusionDense ρ hρ hρ1).induction_on (p:=fun f=>‖actualPalmHilbertSemigroup ρ hρ hρ1 p hp t ht f‖≤‖f‖) f ?_ ?_
  · exact isClosed_le (actualPalmHilbertSemigroup ρ hρ hρ1 p hp t ht).continuous.norm continuous_norm
  · intro g
    obtain ⟨F,hF⟩:=g.property
    change ‖actualPalmHilbertSemigroup ρ hρ hρ1 p hp t ht (g:GlobalCloudL2)‖≤‖(g:GlobalCloudL2)‖
    change actualPalmSupClosureL2Map ρ hρ hρ1 F=(g:GlobalCloudL2) at hF
    rw [←hF,actualPalmHilbertSemigroupIntertwine]
    exact actualPalmSupL2Contraction ρ hρ hρ1 p hp t ht F

#print axioms actualPalmSupL2RangeDense
#print axioms actualPalmHilbertSemigroupIntertwine
#print axioms actualPalmHilbertSemigroupContract
end
end ASEPTwoPin
