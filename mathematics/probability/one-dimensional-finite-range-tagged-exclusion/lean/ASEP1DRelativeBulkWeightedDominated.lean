import ASEP1DRelativeBulkWeightedCount
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRelativeBulkCount_partition (S:Finset ℤ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (τ:ℕ→NNReal) (hτ:Monotone τ)
    (ha:∀s t T:NNReal,s≤t→t≤T→actualRelativeBulkCount S b w a s t+actualRelativeBulkCount S b w a t T=actualRelativeBulkCount S b w a s T) (n:ℕ):
    ∑i∈Finset.range n,actualRelativeBulkCount S b w a (τ i) (τ (i+1))=actualRelativeBulkCount S b w a (τ 0) (τ n):=by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    symm;unfold actualRelativeBulkCount;split_ifs
    · apply Finset.sum_eq_zero;intro v hv;exact if_neg (fun h=>not_lt_of_ge h.2 h.1)
    · rfl
  | succ n ih=>rw [Finset.sum_range_succ,ih,ha _ _ _ (hτ (Nat.zero_le n)) (hτ (Nat.le_succ n))]
theorem actualRelativeBulkWeightedPartition_bound (S:Finset ℤ) (b w:ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (hst:s≤t) (g:NNReal→ℝ) (C:ℝ) (hg:∀v,|g v|≤C)
    (ha:∀s t T:NNReal,s≤t→t≤T→actualRelativeBulkCount S b w a s t+actualRelativeBulkCount S b w a t T=actualRelativeBulkCount S b w a s T) (n:ℕ):
    |actualRelativeBulkWeightedPartition S b w a s t g n|≤C*actualRelativeBulkCount S b w a s t:=by
  let τ:=rankMeshTime s (rankMeshWidth s t n)
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have he:τ (n+1)=t:=rankMeshTime_end s t hst n
  have h0:τ 0=s:=by simp [τ,rankMeshTime]
  unfold actualRelativeBulkWeightedPartition
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑i∈Finset.range (n+1),C*actualRelativeBulkCount S b w a (τ i) (τ (i+1)):=by
      apply Finset.sum_le_sum;intro i hi
      rw [abs_mul,abs_of_nonneg (actualRelativeBulkCount_nonneg S b w a _ _)]
      exact mul_le_mul_of_nonneg_right (hg _) (actualRelativeBulkCount_nonneg S b w a _ _)
    _=_:=by rw [←Finset.mul_sum,actualRelativeBulkCount_partition S b w a τ hτ ha,h0,he]
#print axioms actualRelativeBulkCount_partition
#print axioms actualRelativeBulkWeightedPartition_bound
end
end ASEP1D
