import ASEPFiniteRangeCycleInsidePalmMask
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCycleInsideMaskInjective {ι:Type*} [Fintype ι] :
    Function.Injective (fun p:Σt:ι,({j:ι//j≠t})→Bool=>asepFiniteRangeCycleInsideMask p.1 p.2):=by
  rintro ⟨t,m⟩ ⟨s,n⟩ H
  change asepFiniteRangeCycleInsideMask t m=asepFiniteRangeCycleInsideMask s n at H
  have h:t=s:=by
    apply (asepFiniteRangeCycleInsideMaskTag s n t).mp
    rw [←H]
    exact (asepFiniteRangeCycleInsideMaskTag t m t).mpr rfl
  subst s
  congr
  funext j
  have he:=congrFun H j.val
  unfold asepFiniteRangeCycleInsideMask at he
  rw [dif_neg j.property,dif_neg j.property] at he
  cases hm:m j <;> cases hn:n j <;> simp_all

theorem asepFiniteRangeCycleInsideMaskSum {ι E:Type*} [Fintype ι] [AddCommMonoid E]
    (F:ASEPFiniteRangeCycleState ι→E):
    (∑t:ι,∑m:({j:ι//j≠t})→Bool,F (asepFiniteRangeCycleInsideMask t m))=
      ∑a∈Finset.univ.filter (fun a:ASEPFiniteRangeCycleState ι=>(asepFiniteRangeCycleTagIndices a).card=1),F a:=by
  rw [←Fintype.sum_sigma (fun p:Σ t:ι,({j:ι//j≠t})→Bool=>F (asepFiniteRangeCycleInsideMask p.1 p.2))]
  apply Finset.sum_bij (fun p hp=>asepFiniteRangeCycleInsideMask p.1 p.2)
  · intro p hp
    simp [asepFiniteRangeCycleInsideMaskCard]
  · intro p hp q hq he
    exact asepFiniteRangeCycleInsideMaskInjective he
  · intro a ha
    have H:(asepFiniteRangeCycleTagIndices a).card=1:=(Finset.mem_filter.mp ha).2
    refine ⟨⟨asepFiniteRangeCycleTagIndex a H,fun j=>decide (a j=1)⟩,by simp,?_⟩
    exact asepFiniteRangeCycleInsideMaskReconstruct a H
  · intros;rfl

theorem asepFiniteRangeCycleInsidePalmWeightedSum {ι:Type*} [Fintype ι]
    (ρ:ℝ) (F:ASEPFiniteRangeCycleState ι→ℂ):
    (∑a, (asepFiniteRangeCyclePalmWeight ρ 1 a:ℂ)*F a)=
      ∑t:ι,∑m:({j:ι//j≠t})→Bool,(actualBernoulliProductWeight ρ m:ℂ)*F (asepFiniteRangeCycleInsideMask t m):=by
  have H:=asepFiniteRangeCycleInsideMaskSum (fun a=>(asepFiniteRangeCyclePalmWeight ρ 1 a:ℂ)*F a)
  simp_rw [asepFiniteRangeCycleInsideMaskWeight] at H
  trans ∑a∈Finset.univ.filter (fun a:ASEPFiniteRangeCycleState ι=>(asepFiniteRangeCycleTagIndices a).card=1),(asepFiniteRangeCyclePalmWeight ρ 1 a:ℂ)*F a
  swap
  · exact H.symm
  rw [←Finset.sum_filter_add_sum_filter_not Finset.univ (fun a:ASEPFiniteRangeCycleState ι=>(asepFiniteRangeCycleTagIndices a).card=1)]
  have H0:(∑a∈Finset.univ.filter (fun a:ASEPFiniteRangeCycleState ι=>¬(asepFiniteRangeCycleTagIndices a).card=1),(asepFiniteRangeCyclePalmWeight ρ 1 a:ℂ)*F a)=0:=by
    apply Finset.sum_eq_zero
    intro a ha
    have h:¬(asepFiniteRangeCycleTagIndices a).card=1:=(Finset.mem_filter.mp ha).2
    unfold asepFiniteRangeCycleTagIndices at h
    simp [asepFiniteRangeCyclePalmWeight,h]
  rw [H0,add_zero]

#print axioms asepFiniteRangeCycleInsideMaskInjective
#print axioms asepFiniteRangeCycleInsideMaskSum
#print axioms asepFiniteRangeCycleInsidePalmWeightedSum
end
end ASEPTwoPin
