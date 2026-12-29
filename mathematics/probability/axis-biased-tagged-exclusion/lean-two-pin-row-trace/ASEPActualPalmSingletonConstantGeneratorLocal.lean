import ASEPActualPalmSingletonConstantLocal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem actualSingletonConstantCutTagZeroLocal (ρ:ℝ) (W V:Finset Site) (j:TaggedShiftKind)
    (hW:insert (squeezeSite (actualPalmDirection j)) V⊆W)
    (hW':(insert (squeezeSite (actualPalmDirection j)) V).map (actualPalmSiteEquiv j).symm.toEmbedding⊆W)
    (B:Finset Site) (hB:B⊆V):
    actualPalmTaggedMarkOperator ρ j (actualSingletonConstantCut W) B=0:=by
  let a:=squeezeSite (actualPalmDirection j)
  have hD:∀A:Finset Site,A⊆insert a V→actualPalmTaggedDifference j (actualSingletonConstantCut W) A=0:=by
    intro A hA
    rw [actualPalmTaggedDifferenceExact]
    unfold actualCloudPermutation actualSingletonConstantCut
    have h1:A⊆W:=hA.trans hW
    have h2:A.map (actualPalmSiteEquiv j).symm.toEmbedding⊆W:=by
      intro x hx
      apply hW'
      obtain ⟨y,hy,rfl⟩:=Finset.mem_map.mp hx
      exact Finset.mem_map.mpr ⟨y,hA hy,rfl⟩
    simp [h1,h2]
  have hB':B⊆insert a V:=hB.trans (Finset.subset_insert _ _)
  unfold actualPalmTaggedMarkOperator
  change actualVacancyBlock ρ a _ B=0
  by_cases h:a∈B
  · rw [actualVacancyBlock_occ ρ a _ B h,hD B hB',hD _ ((Finset.erase_subset _ _).trans hB')]
    ring
  · rw [actualVacancyBlock_empty ρ a _ B h,hD B hB',hD _ (Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_self _ _,hB'⟩)]
    ring

theorem actualSingletonConstantCutGeneratorZeroLocal (ρ:ℝ) (p:Fin 4→ℝ) (V V':Finset Site):
    ∃ W:Finset Site,V'⊆W∧∀B:Finset Site,B⊆V→B.Nonempty→
      actualPalmCylinderGenerator ρ p W (actualSingletonConstantCut W) B=0:=by
  let J:=fun j:TaggedShiftKind=>insert (squeezeSite (actualPalmDirection j)) V
  let K:=fun j:TaggedShiftKind=>(J j)∪(J j).map (actualPalmSiteEquiv j).symm.toEmbedding
  let L:=fun j:TaggedShiftKind=>(actualPalmBulkAffectedSites V (actualPalmDirection j)).biUnion (fun x=>({squeezeSite x,squeezeSite (x+actualPalmDirection j)}:Finset Site))
  let W:=V'∪Finset.univ.biUnion (fun i:Fin 4=>K (actualNearestTagKind i)∪L (actualNearestTagKind i))
  refine ⟨W,Finset.subset_union_left,fun B hB hBn=>?_⟩
  unfold actualPalmCylinderGenerator
  apply Finset.sum_eq_zero;intro i hi
  let j:=actualNearestTagKind i
  have hJ:K j∪L j⊆W:=by
    intro x hx
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,hx⟩)
  have hK:K j⊆W:=Finset.subset_union_left.trans hJ
  have hL:L j⊆W:=Finset.subset_union_right.trans hJ
  have hM:∀x∈actualPalmBulkAffectedSites V (actualPalmDirection j),squeezeSite x∈W∧squeezeSite (x+actualPalmDirection j)∈W:=by
    intro x hx
    constructor <;> apply hL <;> exact Finset.mem_biUnion.mpr ⟨x,hx,by simp⟩
  have hTag:=actualSingletonConstantCutTagZeroLocal ρ W V j (Finset.subset_union_left.trans hK) (Finset.subset_union_right.trans hK) B hB
  unfold actualPalmDirectionGenerator
  rw [hTag]
  have hbulk:(∑x∈actualPalmBulkAffectedSites W (actualPalmDirection j),actualPalmBulkSiteOperator ρ (actualPalmDirection j) x (actualSingletonConstantCut W) B)=0:=by
    apply Finset.sum_eq_zero;intro x hx
    exact actualSingletonConstantCutBulkZeroLocal ρ W V _ x hM B hB hBn
  rw [hbulk,add_zero,mul_zero]

#print axioms actualSingletonConstantCutTagZeroLocal
#print axioms actualSingletonConstantCutGeneratorZeroLocal
end
end ASEPTwoPin
