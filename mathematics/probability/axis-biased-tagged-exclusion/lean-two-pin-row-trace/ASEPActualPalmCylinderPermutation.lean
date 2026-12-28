import ASEPActualPalmCylinderSplit
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

theorem actualCylinderPermutationEval (ρ s:ℝ) (V:Finset Site) (e:Site≃Site)
    (g:Finset Site→ℂ) (η:Site→Bool):
    actualCylinderEval ρ s (V.map e.toEmbedding) (actualCloudPermutation e g) η=
      actualCylinderEval ρ s V g (η∘e):=by
  unfold actualCylinderEval actualCloudPermutation
  symm
  apply Finset.sum_bij (fun B _=>B.map e.toEmbedding)
  · intro B hB
    apply Finset.mem_powerset.mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_map.mp hz
    exact Finset.mem_map.mpr ⟨x,(Finset.mem_powerset.mp hB) hx,rfl⟩
  · intro B _ C _ h
    exact Finset.map_injective e.toEmbedding h
  · intro C hC
    refine ⟨C.map e.symm.toEmbedding,Finset.mem_powerset.mpr ?_,?_⟩
    · intro x hx
      obtain ⟨z,hz,rfl⟩:=Finset.mem_map.mp hx
      obtain ⟨y,hy,hyz⟩:=Finset.mem_map.mp ((Finset.mem_powerset.mp hC) hz)
      simpa [←hyz] using hy
    · simp [Finset.map_map]
  · intro B _
    rw [Finset.prod_map]
    have h:(B.map e.toEmbedding).map e.symm.toEmbedding=B:=by simp [Finset.map_map]
    rw [h]
    rfl

theorem actualCylinderPermutationSupport (V:Finset Site) (e:Site≃Site) (g:Finset Site→ℂ)
    (hG:∀B,¬B⊆V→g B=0):
    ∀B,¬B⊆V.map e.toEmbedding→actualCloudPermutation e g B=0:=by
  intro B hB
  unfold actualCloudPermutation
  apply hG
  intro h
  apply hB
  intro z hz
  exact Finset.mem_map.mpr ⟨e.symm z,h (Finset.mem_map.mpr ⟨z,hz,rfl⟩),e.apply_symm_apply z⟩

theorem actualPalmTaggedDifferenceEval (ρ s:ℝ) (V:Finset Site) (j:TaggedShiftKind)
    (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (η:Site→Bool):
    actualCylinderEval ρ s (actualPalmTagSupport V j) (actualPalmTaggedDifference j g) η=
      actualCylinderEval ρ s V g (η∘actualPalmSiteEquiv j)-actualCylinderEval ρ s V g η:=by
  let e:=actualPalmSiteEquiv j
  unfold actualPalmTagSupport
  have h₁:=actualCylinderEvalEnlarge ρ s (V.map e.toEmbedding) (V∪V.map e.toEmbedding)
    Finset.subset_union_right (actualCloudPermutation e g) (actualCylinderPermutationSupport V e g hG) η
  have h₂:=actualCylinderEvalEnlarge ρ s V (V∪V.map e.toEmbedding) Finset.subset_union_left g hG η
  rw [←actualCylinderPermutationEval ρ s V e g η,h₁,h₂]
  unfold actualCylinderEval
  simp_rw [actualPalmTaggedDifferenceExact,sub_mul]
  rw [Finset.sum_sub_distrib]

#print axioms actualCylinderPermutationEval
#print axioms actualCylinderPermutationSupport
#print axioms actualPalmTaggedDifferenceEval
end
end ASEPTwoPin
