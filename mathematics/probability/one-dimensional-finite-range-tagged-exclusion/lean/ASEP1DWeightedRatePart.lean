import ASEP1DRelativeBulkWeightedDominated
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def weightedRatePartition (s t:NNReal) (n:ℕ) (g r:NNReal→ℝ):ℝ:=
  ∑i∈Finset.range (n+1),g (rankMeshTime s (rankMeshWidth s t n) i)*
    (∫v in (rankMeshTime s (rankMeshWidth s t n) i:ℝ)..(rankMeshTime s (rankMeshWidth s t n) (i+1):ℝ),r v.toNNReal)
theorem weightedRatePartition_bound (s t:NNReal) (hst:s≤t) (n:ℕ) (g r:NNReal→ℝ) (C P:ℝ) (hC:0≤C) (hP:0≤P)
    (hg:∀v,|g v|≤C) (hr:∀v,|r v|≤P):
    |weightedRatePartition s t n g r|≤C*P*((t:ℝ)-(s:ℝ)):=by
  let τ:=rankMeshTime s (rankMeshWidth s t n)
  let d:=rankMeshWidth s t n
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  unfold weightedRatePartition
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑i∈Finset.range (n+1),C*(P*(d:ℝ)):=by
      apply Finset.sum_le_sum;intro i hi
      rw [abs_mul]
      apply mul_le_mul (hg _) _ (abs_nonneg _) hC
      have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(τ i:ℝ)) (b:=(τ (i+1):ℝ)) (C:=P)
        (f:=fun v=>r v.toNNReal) (fun v hv=>by simpa [Real.norm_eq_abs] using hr v.toNNReal)
      have hD:(τ (i+1):ℝ)-(τ i:ℝ)=d:=by rw [show τ (i+1)=τ i+d from rankMeshTime_succ s d i,NNReal.coe_add,add_sub_cancel_left]
      rw [Real.norm_eq_abs,hD,abs_of_nonneg (show (0:ℝ)≤(d:ℝ) from d.2)] at H
      simpa [mul_comm] using H
    _=C*P*((t:ℝ)-(s:ℝ)):=by
      have H:=congrArg (fun x:NNReal=>(x:ℝ)) (rankMeshWidth_mul s t n)
      have H':((n+1:ℕ):ℝ)*(d:ℝ)=(t:ℝ)-(s:ℝ):=by simpa [d,NNReal.coe_sub hst] using H
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [show ((n+1:ℕ):ℝ)*(C*(P*(d:ℝ)))=C*P*(((n+1:ℕ):ℝ)*(d:ℝ)) by ring,H']
#print axioms weightedRatePartition_bound
end
end ASEP1D
