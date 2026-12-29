import ASEPFiniteRangeMarkedRationalMonotone
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedRightCountPredMeasurable (D:Finset Site) (t:NNReal) (i:{z:Site // z∈D}) (n:ℕ):
    MeasurableSet {a:(ASEPFiniteRangeMarkedRealTimePath D)|n∈asepFiniteRangeMarkedRightCountSet D a t i}:=by
  have he:{a:(ASEPFiniteRangeMarkedRealTimePath D)|n∈asepFiniteRangeMarkedRightCountSet D a t i}=
    ⋃q:ℚ,if t<actualPalmMarkedRatTime q then {a:(ASEPFiniteRangeMarkedRealTimePath D)|(asepFiniteRangeMarkedPathState D a (actualPalmMarkedRatTime q)).2 i=n} else ∅:=by
    ext a
    simp only [asepFiniteRangeMarkedRightCountSet,Set.mem_setOf_eq,Set.mem_iUnion]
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
  · exact ((measurable_pi_apply i).comp (measurable_snd.comp (asepFiniteRangeMarkedPathStateMeasurable D _))) (measurableSet_singleton n)
  · exact MeasurableSet.empty

theorem asepFiniteRangeMarkedRightCountMeasurable (D:Finset Site) (t:NNReal) (i:{z:Site // z∈D}):
    Measurable (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedRightCount D a t i):=by
  have h:∀a:(ASEPFiniteRangeMarkedRealTimePath D),∃n,n∈asepFiniteRangeMarkedRightCountSet D a t i:=fun a=>asepFiniteRangeMarkedRightCountSetNonempty D a t i
  have H:=measurable_find h (asepFiniteRangeMarkedRightCountPredMeasurable D t i)
  have he:(fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>asepFiniteRangeMarkedRightCount D a t i)=fun a=>Nat.find (h a):=by
    funext a
    apply le_antisymm
    · exact Nat.sInf_le (Nat.find_spec (h a))
    · exact Nat.find_min' (h a) (Nat.sInf_mem (asepFiniteRangeMarkedRightCountSetNonempty D a t i))
  rw [he];exact H

theorem asepFiniteRangeMarkedRightCountLeftConstant (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (i:{z:Site // z∈D}) (t:NNReal) (ht:0<t):
    ∃u:NNReal,u<t∧∃c:ℕ,∀v:NNReal,u<v→v<t→asepFiniteRangeMarkedRightCount D a v i=c:=by
  let A:Set ℕ:={n|∃v:NNReal,v<t∧asepFiniteRangeMarkedRightCount D a v i=n}
  have hA:A.Nonempty:=⟨_,0,ht,rfl⟩
  have hB:BddAbove A:=⟨asepFiniteRangeMarkedRightCount D a t i,by rintro n ⟨v,hv,rfl⟩;exact asepFiniteRangeMarkedRightCountMono D a i hv.le⟩
  obtain ⟨u,hu,he⟩:=Nat.sSup_mem hA hB
  refine ⟨u,hu,sSup A,fun v huv hvt=>?_⟩
  apply le_antisymm
  · exact le_csSup hB ⟨v,hvt,rfl⟩
  · rw [←he]
    exact asepFiniteRangeMarkedRightCountMono D a i huv.le

#print axioms asepFiniteRangeMarkedRightCountPredMeasurable
#print axioms asepFiniteRangeMarkedRightCountMeasurable
#print axioms asepFiniteRangeMarkedRightCountLeftConstant
end
end ASEPTwoPin
