import ASEP1DLabPiecewiseDualMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
theorem orderedPartition_cover (τ:ℕ→NNReal) (n:ℕ) (v:ℝ) (hv:v∈Ioc (τ 0:ℝ) (τ n:ℝ)):
    ∃i∈Finset.range n,v∈Ioc (τ i:ℝ) (τ (i+1):ℝ):=by
  induction n with
  | zero=>exact False.elim (not_lt_of_ge hv.2 hv.1)
  | succ n ih=>
    by_cases h:v≤(τ n:ℝ)
    · obtain ⟨i,hi,hv'⟩:=ih ⟨hv.1,h⟩
      exact ⟨i,Finset.mem_range.mpr (lt_trans (Finset.mem_range.mp hi) (Nat.lt_succ_self n)),hv'⟩
    · exact ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n),⟨lt_of_not_ge h,hv.2⟩⟩
theorem labPieceStepState_value (τ:ℕ→NNReal) (hτ:Monotone τ) (n:ℕ) (F:ℕ→(ℤ→Bool)→ℝ) (v:ℝ) (η:ℤ→Bool) (i:ℕ)
    (hi:i∈Finset.range n) (hv:v∈Ioc (τ i:ℝ) (τ (i+1):ℝ)):
    labPieceStepState τ n F v η=F i η:=by
  unfold labPieceStepState
  rw [Finset.sum_eq_single i,if_pos hv]
  · intro j hj hji
    rw [if_neg fun hjv=>hji (labPieceTime_disjoint τ hτ v j i hjv hv)]
  · exact fun hn=>False.elim (hn hi)
theorem labMoving_meshError (F:NNReal→LineCylinderSpace) (K:ℝ) (hK:0≤K)
    (hLip:∀s t:NNReal,∀η,|(F s).1 η-(F t).1 η|≤K*|(s:ℝ)-(t:ℝ)|)
    (T:NNReal) (n:ℕ) (v:ℝ) (hv:v∈Ioc (0:ℝ) (T:ℝ)) (η:ℤ→Bool):
    |(F v.toNNReal).1 η-labPieceStepState (rankMeshTime 0 (rankMeshWidth 0 T n)) (n+1) (fun i=>(F (rankMeshTime 0 (rankMeshWidth 0 T n) i)).1) v η|≤K*(rankMeshWidth 0 T n:ℝ):=by
  let d:=rankMeshWidth 0 T n
  let τ:=rankMeshTime 0 d
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have h0:τ 0=0:=by simp [τ,rankMeshTime]
  have hn:τ (n+1)=T:=rankMeshTime_end 0 T (zero_le _) n
  have hv':v∈Ioc (τ 0:ℝ) (τ (n+1):ℝ):=by simpa only [h0,hn,NNReal.coe_zero] using hv
  obtain ⟨i,hi,hvi⟩:=orderedPartition_cover τ (n+1) v hv'
  rw [show labPieceStepState τ (n+1) (fun i=>(F (τ i)).1) v η=(F (τ i)).1 η from labPieceStepState_value τ hτ (n+1) _ v η i hi hvi]
  have hv0:0≤v:=hv.1.le
  have H:=hLip v.toNNReal (τ i) η
  rw [Real.coe_toNNReal v hv0,abs_of_nonneg (sub_nonneg.mpr hvi.1.le)] at H
  have hd:((τ (i+1):NNReal):ℝ)-(τ i:ℝ)=(d:ℝ):=by unfold τ;rw [rankMeshTime_succ];push_cast;ring
  exact H.trans (mul_le_mul_of_nonneg_left (by linarith [hvi.2,hd]) hK)
#print axioms orderedPartition_cover
#print axioms labPieceStepState_value
#print axioms labMoving_meshError
end
end ASEP1D
