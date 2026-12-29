import ASEPActualPalmMarkedRegularizedDoubleGrid
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedMeshCross (N n:ℕ) (hn:0<n) (t:NNReal) (ht:0<t) (hN:t≤N):
    ∃k:Fin (N*n),actualPalmMarkedMeshTime n k<t∧t≤actualPalmMarkedMeshTime n (k+1)∧
      t-1/(n:NNReal)≤actualPalmMarkedMeshTime n k:=by
  let m:=⌈(t:ℝ)*(n:ℝ)⌉₊
  have htn:0<(t:ℝ)*(n:ℝ):=mul_pos (by exact_mod_cast ht) (by positivity)
  have hm:0<m:=Nat.ceil_pos.mpr htn
  let k:=m-1
  have hk:k+1=m:=Nat.sub_add_cancel hm
  have hmN:m≤N*n:=Nat.ceil_le.mpr (by push_cast;exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (by positivity))
  have hkN:k<N*n:=by omega
  refine ⟨⟨k,hkN⟩,?_,?_,?_⟩
  · apply NNReal.coe_lt_coe.mp
    change (k:ℝ)/(n:ℝ)<(t:ℝ)
    apply (div_lt_iff₀ (by positivity:(0:ℝ)<n)).mpr
    exact Nat.lt_ceil.mp (show k<m by omega)
  · apply NNReal.coe_le_coe.mp
    change (t:ℝ)≤((k+1:ℕ):ℝ)/(n:ℝ)
    rw [hk]
    exact (le_div_iff₀ (by positivity:(0:ℝ)<n)).mpr (Nat.le_ceil _)
  · have htm:actualPalmMarkedMeshTime n (k+1)=actualPalmMarkedMeshTime n k+1/(n:NNReal):=by
      apply NNReal.coe_injective
      push_cast
      have H:=actualPalmMarkedMeshTimeStep n k hn
      linarith
    have H:(t:NNReal)≤actualPalmMarkedMeshTime n k+1/(n:NNReal):=by
      rw [←htm]
      apply NNReal.coe_le_coe.mp
      change (t:ℝ)≤((k+1:ℕ):ℝ)/(n:ℝ)
      rw [hk]
      exact (le_div_iff₀ (by positivity:(0:ℝ)<n)).mpr (Nat.le_ceil _)
    exact tsub_le_iff_right.mpr H

theorem actualPalmMarkedDoubleJumpMeshEventually (a:ActualPalmMarkedRealTimePath) (N:ℕ) (t:NNReal)
    (ht:0<t) (hN:t≤N) (u:NNReal) (hu:u<t) (c:ActualPalmCountRegister)
    (hc:∀v:NNReal,u<v→v<t→actualPalmMarkedCountRegularization a v=c)
    (hjump:actualPalmCountTotal c+2≤actualPalmCountTotal (actualPalmMarkedCountRegularization a t)):
    ∃M:ℕ,∀n:ℕ,M≤n→a∈actualPalmMarkedDoubleMeshEvent N n:=by
  obtain ⟨M,hM⟩:=exists_nat_gt (1/((t:ℝ)-(u:ℝ)))
  have htu:0<(t:ℝ)-(u:ℝ):=sub_pos.mpr (by exact_mod_cast hu)
  have hM0:0<M:=by
    have h:0<(M:ℝ):=(by positivity:0<1/((t:ℝ)-(u:ℝ))).trans hM
    exact_mod_cast h
  refine ⟨M,fun n hn=>?_⟩
  have hn0:0<n:=hM0.trans_le hn
  have hn':(1:ℝ)/((t:ℝ)-(u:ℝ))<n:=hM.trans_le (by exact_mod_cast hn)
  have hstep:(1:ℝ)/(n:ℝ)<(t:ℝ)-(u:ℝ):=by
    apply (div_lt_iff₀ (by positivity:(0:ℝ)<n)).mpr
    have H:1<(n:ℝ)*((t:ℝ)-(u:ℝ)):=(div_lt_iff₀ htu).mp hn'
    nlinarith
  obtain ⟨k,hk,hk',hk''⟩:=actualPalmMarkedMeshCross N n hn0 t ht hN
  have hku:u<actualPalmMarkedMeshTime n k:=by
    have H:(u:ℝ)<(t:ℝ)-1/(n:ℝ):=by linarith
    apply NNReal.coe_lt_coe.mp
    have hT:1/(n:NNReal)≤t:=by
      apply NNReal.coe_le_coe.mp
      push_cast
      exact (hstep.trans_le (sub_le_self _ (show 0≤(u:ℝ) from u.2))).le
    have H':((t-1/(n:NNReal):NNReal):ℝ)≤(actualPalmMarkedMeshTime n k:ℝ):=by exact_mod_cast hk''
    rw [NNReal.coe_sub hT] at H'
    push_cast at H'
    linarith
  unfold actualPalmMarkedDoubleMeshEvent
  refine Set.mem_iUnion.mpr ⟨k,?_⟩
  change actualPalmCountTotal (actualPalmMarkedCountRegularization a (actualPalmMarkedMeshTime n k))+2≤_
  rw [hc _ hku hk]
  apply hjump.trans
  unfold actualPalmCountTotal
  exact Finset.sum_le_sum fun i _=>actualPalmMarkedCountRegularizationMono a hk' i

#print axioms actualPalmMarkedMeshCross
#print axioms actualPalmMarkedDoubleJumpMeshEventually
end
end ASEPTwoPin
