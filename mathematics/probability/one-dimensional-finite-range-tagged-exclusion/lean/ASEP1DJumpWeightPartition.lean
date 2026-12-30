import ASEP1DOrderRerootMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem finiteJumpWeightPartition {G:Type*} [AddCommGroup G] (J:Finset NNReal) (w:NNReal→G) (τ:ℕ→NNReal)
    (hτ:Monotone τ) (n:ℕ):
    (∑i∈Finset.range n,∑j∈J,if τ i<j ∧ j≤τ (i+1) then w j else 0)=
      ∑j∈J,if τ 0<j ∧ j≤τ n then w j else 0:=by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hstep:∀i,(if τ i<j∧j≤τ (i+1) then w j else 0)=
    (if j≤τ (i+1) then w j else 0)-(if j≤τ i then w j else 0):=by
    intro i
    have H:=hτ (Nat.le_succ i)
    split_ifs <;> simp_all <;> order
  rw [Finset.sum_congr rfl (fun i _=>hstep i)]
  have H:=Finset.sum_range_sub (fun i=>if j≤τ i then w j else 0) n
  rw [H]
  have H0:=hτ (Nat.zero_le n)
  by_cases h0:j≤τ 0
  · have hn:j≤τ n:=h0.trans H0
    simp [h0,hn,not_lt.mpr h0]
  · by_cases hn:j≤τ n
    · simp [h0,hn,lt_of_not_ge h0]
    · simp [h0,hn]
theorem finiteJumpSet_interval_increment (f:NNReal→ℤ) (T s t:NNReal) (hs:s≤t) (ht:t≤T)
    (J:Finset NNReal) (hL:∀t:NNReal,0<t→∃b,leftConstantAt f t b)
    (hR:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v=f t)
    (hJ:∀t:NNReal,t≤T→localHasJump f t→t∈J):
    f t-f s=∑j∈J,if s<j∧j≤t then jumpDeltaInt f j else 0:=by
  rw [←Finset.sum_filter]
  apply finiteJumpSumInt_interval f s t hs _ hL hR
  · intro v hsv hvt hj;exact Finset.mem_filter.mpr ⟨hJ v (hvt.trans ht) hj,hsv,hvt⟩
  · intro v hv;exact ((Finset.mem_filter.mp hv).2).1
  · intro v hv;exact ((Finset.mem_filter.mp hv).2).2
theorem finiteJumpSet_interval_abs_bound (f:NNReal→ℤ) (T s t:NNReal) (hs:s≤t) (ht:t≤T)
    (J:Finset NNReal) (hL:∀t:NNReal,0<t→∃b,leftConstantAt f t b)
    (hR:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v=f t)
    (hJ:∀t:NNReal,t≤T→localHasJump f t→t∈J):
    |(f t-f s:ℤ)|≤∑j∈J,if s<j∧j≤t then |jumpDeltaInt f j| else 0:=by
  rw [finiteJumpSet_interval_increment f T s t hs ht J hL hR hJ]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum;intro j _
  split_ifs <;> simp
theorem finiteJumpSet_mesh_abs_bound (f:NNReal→ℤ) (T:NNReal) (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (ht:τ n≤T)
    (J:Finset NNReal) (hL:∀t:NNReal,0<t→∃b,leftConstantAt f t b)
    (hR:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v=f t)
    (hJ:∀t:NNReal,t≤T→localHasJump f t→t∈J):
    (∑i∈Finset.range n,|f (τ (i+1))-f (τ i)|)≤∑j∈J,if τ 0<j∧j≤τ n then |jumpDeltaInt f j| else 0:=by
  calc
    _≤∑i∈Finset.range n,∑j∈J,if τ i<j∧j≤τ (i+1) then |jumpDeltaInt f j| else 0:=by
      apply Finset.sum_le_sum;intro i hi
      exact finiteJumpSet_interval_abs_bound f T (τ i) (τ (i+1)) (hτ (Nat.le_succ i))
        ((hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).trans ht) J hL hR hJ
    _=_:=finiteJumpWeightPartition J (fun j=>|jumpDeltaInt f j|) τ hτ n
#print axioms finiteJumpWeightPartition
#print axioms finiteJumpSet_interval_increment
#print axioms finiteJumpSet_interval_abs_bound
#print axioms finiteJumpSet_mesh_abs_bound
end
end ASEP1D
