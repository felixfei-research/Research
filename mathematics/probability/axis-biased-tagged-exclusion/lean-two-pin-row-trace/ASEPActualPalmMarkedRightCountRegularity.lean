import ASEPActualPalmMarkedRationalMonotone
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedRightCountPredMeasurable (t:NNReal) (i:Fin 4) (n:ℕ):
    MeasurableSet {a:ActualPalmMarkedRealTimePath|n∈actualPalmMarkedRightCountSet a t i}:=by
  have he:{a:ActualPalmMarkedRealTimePath|n∈actualPalmMarkedRightCountSet a t i}=
    ⋃q:ℚ,if t<actualPalmMarkedRatTime q then {a:ActualPalmMarkedRealTimePath|(actualPalmMarkedPathState a (actualPalmMarkedRatTime q)).2 i=n} else ∅:=by
    ext a
    simp only [actualPalmMarkedRightCountSet,Set.mem_setOf_eq,Set.mem_iUnion]
    constructor
    · rintro ⟨q,hq,h⟩;exact ⟨q,by simp [hq,h]⟩
    · rintro ⟨q,h⟩
      by_cases hq:t<actualPalmMarkedRatTime q
      · exact ⟨q,hq,by simpa [hq] using h⟩
      · simp [hq] at h
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  split_ifs
  · exact ((measurable_pi_apply i).comp (measurable_snd.comp (actualPalmMarkedPathStateMeasurable _))) (measurableSet_singleton n)
  · exact MeasurableSet.empty

theorem actualPalmMarkedRightCountMeasurable (t:NNReal) (i:Fin 4):
    Measurable (fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedRightCount a t i):=by
  have h:∀a:ActualPalmMarkedRealTimePath,∃n,n∈actualPalmMarkedRightCountSet a t i:=fun a=>actualPalmMarkedRightCountSetNonempty a t i
  have H:=measurable_find h (actualPalmMarkedRightCountPredMeasurable t i)
  have he:(fun a:ActualPalmMarkedRealTimePath=>actualPalmMarkedRightCount a t i)=fun a=>Nat.find (h a):=by
    funext a
    apply le_antisymm
    · exact Nat.sInf_le (Nat.find_spec (h a))
    · exact Nat.find_min' (h a) (Nat.sInf_mem (actualPalmMarkedRightCountSetNonempty a t i))
  rw [he];exact H

theorem actualPalmMarkedRightCountLeftConstant (a:ActualPalmMarkedRealTimePath) (i:Fin 4) (t:NNReal) (ht:0<t):
    ∃u:NNReal,u<t∧∃c:ℕ,∀v:NNReal,u<v→v<t→actualPalmMarkedRightCount a v i=c:=by
  let A:Set ℕ:={n|∃v:NNReal,v<t∧actualPalmMarkedRightCount a v i=n}
  have hA:A.Nonempty:=⟨_,0,ht,rfl⟩
  have hB:BddAbove A:=⟨actualPalmMarkedRightCount a t i,by rintro n ⟨v,hv,rfl⟩;exact actualPalmMarkedRightCountMono a i hv.le⟩
  obtain ⟨u,hu,he⟩:=Nat.sSup_mem hA hB
  refine ⟨u,hu,sSup A,fun v huv hvt=>?_⟩
  apply le_antisymm
  · exact le_csSup hB ⟨v,hvt,rfl⟩
  · rw [←he]
    exact actualPalmMarkedRightCountMono a i huv.le

#print axioms actualPalmMarkedRightCountPredMeasurable
#print axioms actualPalmMarkedRightCountMeasurable
#print axioms actualPalmMarkedRightCountLeftConstant
end
end ASEPTwoPin
