import ASEP1DWeightedRatePart
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem integral_partition (f:ℝ→ℝ) (τ:ℕ→NNReal)
    (hI:∀a b:NNReal,IntervalIntegrable f volume (a:ℝ) (b:ℝ)) (n:ℕ):
    ∑i∈Finset.range n,(∫v in (τ i:ℝ)..(τ (i+1):ℝ),f v)=∫v in (τ 0:ℝ)..(τ n:ℝ),f v:=by
  induction n with
  | zero=>simp
  | succ n ih=>rw [Finset.sum_range_succ,ih,intervalIntegral.integral_add_adjacent_intervals (hI _ _) (hI _ _)]
theorem weightedRatePartition_error (s t:NNReal) (hst:s≤t) (n:ℕ) (g r:NNReal→ℝ) (C P:ℝ) (hC:0≤C) (hP:0≤P)
    (hg:∀v,|g v|≤C) (hr:∀v,|r v|≤P)
    (hI:∀a b:NNReal,IntervalIntegrable (fun v:ℝ=>r v.toNNReal) volume (a:ℝ) (b:ℝ))
    (hIg:∀a b:NNReal,IntervalIntegrable (fun v:ℝ=>g v.toNNReal*r v.toNNReal) volume (a:ℝ) (b:ℝ))
    (hG1:∀t:NNReal,0<t→∃b,leftConstantAt g t b)
    (hG2:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→g v=g t)
    (J:Finset NNReal) (hJ:∀v:NNReal,v≤t→localHasJump g v→v∈J):
    |weightedRatePartition s t n g r-(∫v in (s:ℝ)..(t:ℝ),g v.toNNReal*r v.toNNReal)|≤
      (J.card:ℝ)*(2*C*P*(rankMeshWidth s t n:ℝ)):=by
  let τ:=rankMeshTime s (rankMeshWidth s t n)
  let d:=rankMeshWidth s t n
  let K:=2*C*P*(d:ℝ)
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have he:τ (n+1)=t:=rankMeshTime_end s t hst n
  have h0:τ 0=s:=by simp [τ,rankMeshTime]
  have hsum:=integral_partition (fun v:ℝ=>g v.toNNReal*r v.toNNReal) τ hIg (n+1)
  rw [he,h0] at hsum
  unfold weightedRatePartition
  rw [←hsum,←Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑i∈Finset.range (n+1),∑j∈J,if τ i<j∧j≤τ (i+1) then K else 0:=by
      apply Finset.sum_le_sum
      intro i hi
      have hi':τ (i+1)≤t:=he ▸ hτ (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
      by_cases h:∃j∈J,τ i<j∧j≤τ (i+1)
      · obtain ⟨j,hj,hj'⟩:=h
        have hK:0≤K:=by unfold K;positivity
        apply le_trans _ (show K≤∑j∈J,if τ i<j∧j≤τ (i+1) then K else 0 from by
          calc
            K=(if τ i<j∧j≤τ (i+1) then K else 0):=(if_pos hj').symm
            _≤_:=Finset.single_le_sum (f:=fun j:NNReal=>if τ i<j∧j≤τ (i+1) then K else 0) (fun j hj=>by dsimp only;split_ifs <;> positivity) hj)
        change |g (τ i)*(∫v in (τ i:ℝ)..(τ (i+1):ℝ),r v.toNNReal)-
          ∫v in (τ i:ℝ)..(τ (i+1):ℝ),g v.toNNReal*r v.toNNReal|≤K
        rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub ((hI _ _).const_mul _) (hIg _ _),←Real.norm_eq_abs]
        have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=(τ i:ℝ)) (b:=(τ (i+1):ℝ)) (C:=2*C*P)
          (f:=fun v=>g (τ i)*r v.toNNReal-g v.toNNReal*r v.toNNReal) (fun v hv=>by
            rw [Real.norm_eq_abs];dsimp only;rw [←sub_mul,abs_mul]
            exact mul_le_mul ((abs_sub _ _).trans (by linarith [hg (τ i),hg v.toNNReal])) (hr _) (abs_nonneg _) (by positivity))
        have hD:(τ (i+1):ℝ)-(τ i:ℝ)=d:=by rw [show τ (i+1)=τ i+d from rankMeshTime_succ s d i,NNReal.coe_add,add_sub_cancel_left]
        rw [hD,abs_of_nonneg (show (0:ℝ)≤(d:ℝ) from d.2)] at H
        exact H
      · have hn:∀j∈J,¬(τ i<j∧j≤τ (i+1)):=fun j hj H=>h ⟨j,hj,H⟩
        rw [Finset.sum_eq_zero (fun j hj=>if_neg (hn j hj))]
        have he':∀v∈uIcc (τ i:ℝ) (τ (i+1):ℝ),g v.toNNReal=g (τ i):=by
          intro v hv
          rw [uIcc_of_le (NNReal.coe_le_coe.mpr (hτ (Nat.le_succ i)))] at hv
          have h1:τ i≤v.toNNReal:=by rw [←Real.toNNReal_coe (r:=τ i)];exact Real.toNNReal_mono hv.1
          have h2:v.toNNReal≤τ (i+1):=by rw [←Real.toNNReal_coe (r:=τ (i+1))];exact Real.toNNReal_mono hv.2
          symm
          exact locallyRegular_noJumpConstant g (τ i) v.toNNReal h1 hG1 hG2
            (fun u hu hut huJ=>h ⟨u,hJ u (hut.trans (h2.trans hi')) huJ,hu,hut.trans h2⟩)
        change |g (τ i)*(∫v in (τ i:ℝ)..(τ (i+1):ℝ),r v.toNNReal)-
          ∫v in (τ i:ℝ)..(τ (i+1):ℝ),g v.toNNReal*r v.toNNReal|≤0
        rw [←intervalIntegral.integral_const_mul]
        have hh:(∫v in (τ i:ℝ)..(τ (i+1):ℝ),g (τ i)*r v.toNNReal)=
            ∫v in (τ i:ℝ)..(τ (i+1):ℝ),g v.toNNReal*r v.toNNReal:=
          intervalIntegral.integral_congr (fun v hv=>by rw [he' v hv])
        rw [hh,sub_self,abs_zero]
    _=∑j∈J,if τ 0<j∧j≤τ (n+1) then K else 0:=finiteJumpWeightPartition J (fun _=>K) τ hτ (n+1)
    _≤_:=by
      calc
        _≤∑j∈J,K:=Finset.sum_le_sum (fun j hj=>by split_ifs;exact le_rfl;unfold K;positivity)
        _=_:=by simp [K,nsmul_eq_mul,d]
#print axioms integral_partition
#print axioms weightedRatePartition_error
end
end ASEP1D
