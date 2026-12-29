import ASEPFiniteRangeCycleFillPhysicalUpdate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeCycleInsideMask {ι:Type*} (t:ι) (m:({j:ι//j≠t})→Bool):ASEPFiniteRangeCycleState ι:=
  fun j=>if h:j=t then 2 else if m ⟨j,h⟩ then 1 else 0

theorem asepFiniteRangeCycleInsideMaskTag {ι:Type*} (t:ι) (m:({j:ι//j≠t})→Bool) (j:ι):
    asepFiniteRangeCycleInsideMask t m j=2↔j=t:=by
  unfold asepFiniteRangeCycleInsideMask
  by_cases h:j=t
  · simp [h]
  · rw [dif_neg h]
    cases H:m ⟨j,h⟩ <;> simp [H,h]

theorem asepFiniteRangeCycleInsideMaskCard {ι:Type*} [Fintype ι] (t:ι) (m:({j:ι//j≠t})→Bool):
    (asepFiniteRangeCycleTagIndices (asepFiniteRangeCycleInsideMask t m)).card=1:=by
  apply (asepFiniteRangeCycleTagCardOne _).mpr
  exact ⟨t,(asepFiniteRangeCycleInsideMaskTag t m t).mpr rfl,fun j hj=>(asepFiniteRangeCycleInsideMaskTag t m j).mp hj⟩

theorem asepFiniteRangeCycleInsideMaskIndex {ι:Type*} [Fintype ι] (t:ι) (m:({j:ι//j≠t})→Bool):
    asepFiniteRangeCycleTagIndex (asepFiniteRangeCycleInsideMask t m) (asepFiniteRangeCycleInsideMaskCard t m)=t:=by
  symm
  apply (asepFiniteRangeCycleTagIndexExact _ _ _).mp
  exact (asepFiniteRangeCycleInsideMaskTag t m t).mpr rfl

theorem asepFiniteRangeCycleInsideMaskReconstruct {ι:Type*} [Fintype ι] (a:ASEPFiniteRangeCycleState ι)
    (ha:(asepFiniteRangeCycleTagIndices a).card=1):
    asepFiniteRangeCycleInsideMask (asepFiniteRangeCycleTagIndex a ha) (fun j=>decide (a j=1))=a:=by
  funext j
  let t:=asepFiniteRangeCycleTagIndex a ha
  by_cases h:j=t
  · have H:a j=2:=(asepFiniteRangeCycleTagIndexExact a ha j).mpr h
    unfold asepFiniteRangeCycleInsideMask
    rw [dif_pos h,H]
  · have H:a j≠2:=fun he=>h ((asepFiniteRangeCycleTagIndexExact a ha j).mp he)
    unfold asepFiniteRangeCycleInsideMask
    rw [dif_neg h]
    generalize he:a j=k at H ⊢
    fin_cases k <;> simp_all

theorem asepFiniteRangeCycleInsideMaskWeight {ι:Type*} [Fintype ι] (ρ:ℝ)
    (t:ι) (m:({j:ι//j≠t})→Bool):
    asepFiniteRangeCyclePalmWeight ρ 1 (asepFiniteRangeCycleInsideMask t m)=actualBernoulliProductWeight ρ m:=by
  unfold asepFiniteRangeCyclePalmWeight
  have H:=asepFiniteRangeCycleInsideMaskCard t m
  unfold asepFiniteRangeCycleTagIndices at H
  rw [if_pos H]
  unfold actualBernoulliProductWeight
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ t)]
  have Ht:asepFiniteRangeCycleLabelWeight ρ (asepFiniteRangeCycleInsideMask t m t)=1:=by simp [asepFiniteRangeCycleInsideMask,asepFiniteRangeCycleLabelWeight]
  rw [Ht,one_mul]
  apply Finset.prod_bij (fun j hj=>⟨j,(Finset.mem_erase.mp hj).1⟩)
  · intro j hj;simp
  · intro j hj k hk he;exact congrArg Subtype.val he
  · intro j hj;exact ⟨j,Finset.mem_erase.mpr ⟨j.property,Finset.mem_univ _⟩,rfl⟩
  · intro j hj
    have h:j≠t:=(Finset.mem_erase.mp hj).1
    unfold asepFiniteRangeCycleInsideMask asepFiniteRangeCycleLabelWeight
    rw [dif_neg h]
    cases Hm:m ⟨j,h⟩ <;> simp [Hm,actualBulkBernoulliWeight]

#print axioms asepFiniteRangeCycleInsideMaskTag
#print axioms asepFiniteRangeCycleInsideMaskCard
#print axioms asepFiniteRangeCycleInsideMaskIndex
#print axioms asepFiniteRangeCycleInsideMaskReconstruct
#print axioms asepFiniteRangeCycleInsideMaskWeight
end
end ASEPTwoPin
