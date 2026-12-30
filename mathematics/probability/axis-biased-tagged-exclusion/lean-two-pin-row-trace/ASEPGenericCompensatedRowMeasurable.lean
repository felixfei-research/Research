import ASEPGenericMartingaleRowMomentLimit
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepCharacteristicPhaseContinuous:Continuous asepCharacteristicPhase:=by
  unfold asepCharacteristicPhase
  fun_prop

theorem asepGenericCompensatedRowMeasurable {Ω:Type*} (past:ℕ→MeasurableSpace Ω) (hmono:Monotone past)
    (x d:ℕ→Ω→ℝ) (n:ℕ)
    (hx:∀k<n,@StronglyMeasurable Ω ℝ _ (past (k+1)) (x k))
    (hd:∀k<n,@StronglyMeasurable Ω ℝ _ (past (k+1)) (d k)):
    @StronglyMeasurable Ω ℂ _ (past n) (asepCompensatedCharacteristicRow x d n):=by
  have hX:@StronglyMeasurable Ω ℝ _ (past n) (fun a=>∑k∈Finset.range n,x k a):=by
    rw [show (fun a=>∑k∈Finset.range n,x k a)=∑k∈Finset.range n,x k by ext a;simp]
    exact (Finset.stronglyMeasurable_sum (Finset.range n) fun k hk=>
      (hx k (Finset.mem_range.mp hk)).mono (hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))))
  have hD:@StronglyMeasurable Ω ℝ _ (past n) (fun a=>∑k∈Finset.range n,d k a):=by
    rw [show (fun a=>∑k∈Finset.range n,d k a)=∑k∈Finset.range n,d k by ext a;simp]
    exact (Finset.stronglyMeasurable_sum (Finset.range n) fun k hk=>
      (hd k (Finset.mem_range.mp hk)).mono (hmono (Nat.succ_le_of_lt (Finset.mem_range.mp hk))))
  exact (asepCharacteristicPhaseContinuous.comp_stronglyMeasurable hX).mul
    (Complex.continuous_exp.comp_stronglyMeasurable (Complex.continuous_ofReal.comp_stronglyMeasurable hD))

#print axioms asepCharacteristicPhaseContinuous
#print axioms asepGenericCompensatedRowMeasurable
end
end ASEPTwoPin
