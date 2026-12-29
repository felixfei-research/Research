import ASEPActualPalmHorizontalPurePreserveExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualOrdinaryTranslationSkewPair (e:Site≃Site) (f g:GlobalCloudL2):ℂ:=
  inner ℂ g (actualCloudPermutationLp e f-actualCloudPermutationLp e.symm f)

theorem actualCollectiveSkewPair (e:Site≃Site) (f g:GlobalCloudL2) (S:Finset (Finset Site))
    (hf:∀B∉S,f B=0) (hg:∀B∉S,g B=0):
    (∑B∈S,star (g B)*(f (B.map e.toEmbedding)-f B))-
      star (∑B∈S,star (f B)*(g (B.map e.toEmbedding)-g B))=
      -actualOrdinaryTranslationSkewPair e f g:=by
  have H (u v:GlobalCloudL2) (hu:∀B∉S,u B=0):
      (∑B∈S,star (u B)*(v (B.map e.toEmbedding)-v B))=
        inner ℂ u (actualCloudPermutationLp e.symm v)-inner ℂ u v:=by
    rw [←inner_sub_right,actualGlobalCloudInnerExact,actualCylinderInnerFiniteClouds S _ _ hu]
    apply Finset.sum_congr rfl
    intro B hB
    rfl
  rw [H g f hg,H f g hf,star_sub]
  unfold actualOrdinaryTranslationSkewPair
  rw [inner_sub_right]
  rw [show star (inner ℂ f (actualCloudPermutationLp e.symm g))=
      inner ℂ (actualCloudPermutationLp e.symm g) f from inner_conj_symm (𝕜:=ℂ) _ _]
  rw [←actualCloudPermutationLpAdjoint e g f]
  rw [show star (inner ℂ f g)=inner ℂ g f from inner_conj_symm (𝕜:=ℂ) _ _]
  ring

#print axioms actualCollectiveSkewPair
end
end ASEPTwoPin
