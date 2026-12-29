import ASEPFiniteRangeCycleInsidePalmWeightedSum
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeCycleOutsideMask {ι:Type*} (m:ι→Bool):ASEPFiniteRangeCycleState ι:=fun i=>if m i then 1 else 0

theorem asepFiniteRangeCycleOutsideMaskNoTag {ι:Type*} (m:ι→Bool) (i:ι):
    asepFiniteRangeCycleOutsideMask m i≠2:=by unfold asepFiniteRangeCycleOutsideMask;split_ifs <;> decide

theorem asepFiniteRangeCycleOutsideMaskCard {ι:Type*} [Fintype ι] (m:ι→Bool):
    (asepFiniteRangeCycleTagIndices (asepFiniteRangeCycleOutsideMask m)).card=0:=by
  unfold asepFiniteRangeCycleTagIndices
  have H:(Finset.univ.filter fun i=>asepFiniteRangeCycleOutsideMask m i=2)=∅:=by
    ext i
    simp [asepFiniteRangeCycleOutsideMaskNoTag]
  rw [H,Finset.card_empty]

theorem asepFiniteRangeCycleOutsideMaskWeight {ι:Type*} [Fintype ι] (ρ:ℝ) (m:ι→Bool):
    asepFiniteRangeCyclePalmWeight ρ 0 (asepFiniteRangeCycleOutsideMask m)=actualBernoulliProductWeight ρ m:=by
  unfold asepFiniteRangeCyclePalmWeight
  have H:=asepFiniteRangeCycleOutsideMaskCard m
  unfold asepFiniteRangeCycleTagIndices at H
  rw [if_pos H]
  unfold actualBernoulliProductWeight
  apply Finset.prod_congr rfl
  intro i _
  unfold asepFiniteRangeCycleLabelWeight asepFiniteRangeCycleOutsideMask actualBulkBernoulliWeight
  cases h:m i <;> simp [h]

theorem asepFiniteRangeCycleOutsideMaskInjective {ι:Type*}:
    Function.Injective (asepFiniteRangeCycleOutsideMask (ι:=ι)):=by
  intro m n h
  funext i
  have H:=congrFun h i
  unfold asepFiniteRangeCycleOutsideMask at H
  cases hm:m i <;> cases hn:n i <;> simp_all

theorem asepFiniteRangeCycleOutsideMaskReconstruct {ι:Type*} [Fintype ι] (a:ASEPFiniteRangeCycleState ι)
    (ha:(asepFiniteRangeCycleTagIndices a).card=0):
    asepFiniteRangeCycleOutsideMask (fun i=>decide (a i=1))=a:=by
  funext i
  have H:a i≠2:=by
    intro h
    have he:i∈asepFiniteRangeCycleTagIndices a:=by simp [asepFiniteRangeCycleTagIndices,h]
    rw [Finset.card_eq_zero.mp ha] at he
    simpa using he
  unfold asepFiniteRangeCycleOutsideMask
  generalize h:a i=k at H ⊢
  fin_cases k <;> simp_all

theorem asepFiniteRangeCycleOutsidePalmWeightedSum {ι:Type*} [Fintype ι] (ρ:ℝ) (F:ASEPFiniteRangeCycleState ι→ℂ):
    (∑a,(asepFiniteRangeCyclePalmWeight ρ 0 a:ℂ)*F a)=∑m:ι→Bool,(actualBernoulliProductWeight ρ m:ℂ)*F (asepFiniteRangeCycleOutsideMask m):=by
  have H:(∑m:ι→Bool,(asepFiniteRangeCyclePalmWeight ρ 0 (asepFiniteRangeCycleOutsideMask m):ℂ)*F (asepFiniteRangeCycleOutsideMask m))=
      ∑a∈Finset.univ.filter (fun a:ASEPFiniteRangeCycleState ι=>(asepFiniteRangeCycleTagIndices a).card=0),(asepFiniteRangeCyclePalmWeight ρ 0 a:ℂ)*F a:=by
    apply Finset.sum_bij (fun m hm=>asepFiniteRangeCycleOutsideMask m)
    · intro m hm;exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,asepFiniteRangeCycleOutsideMaskCard m⟩
    · intro m hm n hn he;exact asepFiniteRangeCycleOutsideMaskInjective he
    · intro a ha
      exact ⟨fun i=>decide (a i=1),Finset.mem_univ _,asepFiniteRangeCycleOutsideMaskReconstruct a (Finset.mem_filter.mp ha).2⟩
    · intros;rfl
  simp_rw [asepFiniteRangeCycleOutsideMaskWeight] at H
  rw [H]
  rw [←Finset.sum_filter_add_sum_filter_not Finset.univ (fun a:ASEPFiniteRangeCycleState ι=>(asepFiniteRangeCycleTagIndices a).card=0)]
  have H0:(∑a∈Finset.univ.filter (fun a:ASEPFiniteRangeCycleState ι=>¬(asepFiniteRangeCycleTagIndices a).card=0),(asepFiniteRangeCyclePalmWeight ρ 0 a:ℂ)*F a)=0:=by
    apply Finset.sum_eq_zero
    intro a ha
    have h:¬(asepFiniteRangeCycleTagIndices a).card=0:=(Finset.mem_filter.mp ha).2
    unfold asepFiniteRangeCycleTagIndices at h
    simp [asepFiniteRangeCyclePalmWeight,h]
  rw [H0,add_zero]

#print axioms asepFiniteRangeCycleOutsideMaskCard
#print axioms asepFiniteRangeCycleOutsideMaskWeight
#print axioms asepFiniteRangeCycleOutsidePalmWeightedSum
end
end ASEPTwoPin
