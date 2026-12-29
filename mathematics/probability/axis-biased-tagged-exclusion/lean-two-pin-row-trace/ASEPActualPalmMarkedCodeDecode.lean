import ASEPActualPalmMarkedRealTimeMarginals
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmCountDecodePred (b:ℕ→Bool) (n:ℕ):Prop:=
  b n=false ∨ ((∀k,b k=true) ∧ n=0)

theorem actualPalmCountDecodeExists (b:ℕ→Bool):∃n,actualPalmCountDecodePred b n:=by
  by_cases h:∃n,b n=false
  · obtain ⟨n,hn⟩:=h;exact ⟨n,Or.inl hn⟩
  · refine ⟨0,Or.inr ⟨?_,rfl⟩⟩
    intro k
    cases hk:b k
    · exact False.elim (h ⟨k,hk⟩)
    · rfl

def actualPalmCountDecode (b:ℕ→Bool):ℕ:=Nat.find (actualPalmCountDecodeExists b)

theorem actualPalmCountDecodeMeasurable:Measurable actualPalmCountDecode:=by
  apply measurable_find (fun b=>actualPalmCountDecodeExists b)
  intro k
  have h:(MeasurableSet {b:ℕ→Bool|∀n,b n=true}):=by
    rw [show {b:ℕ→Bool|∀n,b n=true}=(⋂n:ℕ,{b:ℕ→Bool|b n=true}) by ext b; simp]
    exact MeasurableSet.iInter fun n=>(measurable_pi_apply (X:=fun _:ℕ=>Bool) n) (measurableSet_singleton true)
  by_cases hk:k=0
  · change MeasurableSet {b:ℕ→Bool|actualPalmCountDecodePred b k}
    simp only [actualPalmCountDecodePred,hk,and_true]
    exact ((measurable_pi_apply (X:=fun _:ℕ=>Bool) 0) (measurableSet_singleton false)).union h
  · change MeasurableSet {b:ℕ→Bool|actualPalmCountDecodePred b k}
    simp only [actualPalmCountDecodePred,hk,and_false,or_false]
    exact (measurable_pi_apply (X:=fun _:ℕ=>Bool) k) (measurableSet_singleton false)

theorem actualPalmCountDecodeUnary (c:ℕ):actualPalmCountDecode (fun k=>decide (k<c))=c:=by
  unfold actualPalmCountDecode
  apply (Nat.find_eq_iff _).2
  constructor
  · exact Or.inl (by simp)
  · intro n hn h
    rcases h with h|⟨h,_⟩
    · simp [hn] at h
    · have H:=h c
      simp at H

def actualPalmMarkedDecode (b:ActualPalmMarkedCodeIndex→Bool):ActualPalmMarkedState:=
  (fun x=>b (Sum.inl x),fun i=>actualPalmCountDecode (fun k=>b (Sum.inr (i,k))))

theorem actualPalmMarkedDecodeMeasurable:Measurable actualPalmMarkedDecode:=by
  apply Measurable.prodMk
  · exact measurable_pi_lambda _ fun x=>measurable_pi_apply (Sum.inl x)
  · exact measurable_pi_lambda _ fun i=>actualPalmCountDecodeMeasurable.comp (measurable_pi_lambda _ fun k=>measurable_pi_apply (Sum.inr (i,k)))

theorem actualPalmMarkedDecodeCode (z:ActualPalmMarkedState):actualPalmMarkedDecode (actualPalmMarkedCode z)=z:=by
  apply Prod.ext
  · rfl
  · funext i
    exact actualPalmCountDecodeUnary (z.2 i)

#print axioms actualPalmCountDecodeExists
#print axioms actualPalmCountDecodeMeasurable
#print axioms actualPalmCountDecodeUnary
#print axioms actualPalmMarkedDecodeMeasurable
#print axioms actualPalmMarkedDecodeCode
end
end ASEPTwoPin
