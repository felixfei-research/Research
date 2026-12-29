import ASEPFiniteRangeCyclePalmWeights
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeCycleAbsoluteState {ι:Type*} (v:ι↪Site) (a:Site) (η:Site→Bool):
    ASEPFiniteRangeCycleState ι:=
  fun i=>asepFiniteRangeAbsoluteTagLabels a η (v i)

theorem asepFiniteRangeCycleAbsoluteSwapComm {ι:Type*} [DecidableEq ι]
    (v:ι↪Site) (e:ι≃ι) (i j:ι):
    Equiv.swap (v i) (v (e i)) (v j)=v (Equiv.swap i (e i) j):=by
  by_cases h:j=i
  · subst j
    simp
  by_cases h':j=e i
  · subst j
    simp
  rw [Equiv.swap_apply_of_ne_of_ne h h',Equiv.swap_apply_of_ne_of_ne (fun H=>h (v.injective H)) (fun H=>h' (v.injective H))]

theorem asepFiniteRangeCycleAbsoluteTagSwap {ι:Type*} [DecidableEq ι]
    (v:ι↪Site) (e:ι≃ι) (i:ι) (η:Site→Bool) (hi:v i≠v (e i)):
    asepFiniteRangeCycleAbsoluteState v (v (e i)) (η∘asepFiniteRangePalmEquiv (v (e i)-v i))=
      asepFiniteRangeCycleSwap e i (asepFiniteRangeCycleAbsoluteState v (v i) η):=by
  have H:=asepFiniteRangeAbsoluteTagLabelsPullback (v i) (v (e i)) η (Equiv.swap (v i) (v (e i))) (Equiv.swap_apply_right _ _)
  have H' : asepFiniteRangeRelativePullback (v i) (v (e i)) (Equiv.swap (v i) (v (e i)))=asepFiniteRangePalmEquiv (v (e i)-v i):=
    funext (asepFiniteRangeRelativePullbackTag _ _ hi)
  rw [H'] at H
  funext j
  unfold asepFiniteRangeCycleAbsoluteState asepFiniteRangeCycleSwap
  rw [H]
  simp only [Function.comp_apply]
  rw [asepFiniteRangeCycleAbsoluteSwapComm]

theorem asepFiniteRangeCycleAbsoluteBulkSwap {ι:Type*} [DecidableEq ι]
    (v:ι↪Site) (e:ι≃ι) (i:ι) (a:Site) (η:Site→Bool)
    (hi:v i≠a) (hj:v (e i)≠a):
    asepFiniteRangeCycleAbsoluteState v a (η∘Equiv.swap (squeezeSite (v i-a)) (squeezeSite (v (e i)-a)))=
      asepFiniteRangeCycleSwap e i (asepFiniteRangeCycleAbsoluteState v a η):=by
  have H:=asepFiniteRangeAbsoluteTagLabelsPullback a a η (Equiv.swap (v i) (v (e i))) (Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm)
  have H':asepFiniteRangeRelativePullback a a (Equiv.swap (v i) (v (e i)))=
      (Equiv.swap (squeezeSite (v i-a)) (squeezeSite (v (e i)-a)):Site→Site):=
    funext (asepFiniteRangeRelativePullbackBulk _ _ _ hi hj)
  rw [H'] at H
  funext j
  unfold asepFiniteRangeCycleAbsoluteState asepFiniteRangeCycleSwap
  rw [H]
  simp only [Function.comp_apply]
  rw [asepFiniteRangeCycleAbsoluteSwapComm]

#print axioms asepFiniteRangeCycleAbsoluteSwapComm
#print axioms asepFiniteRangeCycleAbsoluteTagSwap
#print axioms asepFiniteRangeCycleAbsoluteBulkSwap
end
end ASEPTwoPin
