import ASEPActualPalmMarkedMismatchMeshNull
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedMeshStraddleEventually (N:ℕ) (t l r:NNReal)
    (ht:0<t) (hN:t≤N) (hl:l<t) (hr:t<r):
    ∃M:ℕ,∀n:ℕ,M≤n→∃k:Fin (N*n),
      l<actualPalmMarkedMeshTime n k∧actualPalmMarkedMeshTime n k<t∧
      t≤actualPalmMarkedMeshTime n (k+1)∧actualPalmMarkedMeshTime n (k+1)<r:=by
  let δ:=min ((t:ℝ)-(l:ℝ)) ((r:ℝ)-(t:ℝ))
  have hδ:0<δ:=lt_min (sub_pos.mpr (by exact_mod_cast hl)) (sub_pos.mpr (by exact_mod_cast hr))
  obtain ⟨M,hM⟩:=exists_nat_gt (1/δ)
  have hM0:0<M:=by
    have H:0<(M:ℝ):=(by positivity:0<1/δ).trans hM
    exact_mod_cast H
  refine ⟨M,fun n hn=>?_⟩
  have hn0:0<n:=hM0.trans_le hn
  have hn':1/δ<(n:ℝ):=hM.trans_le (by exact_mod_cast hn)
  have hstep:1/(n:ℝ)<δ:=by
    apply (div_lt_iff₀ (by positivity:(0:ℝ)<n)).mpr
    have H:1<(n:ℝ)*δ:=(div_lt_iff₀ hδ).mp hn'
    nlinarith
  have hstepl:1/(n:ℝ)<(t:ℝ)-(l:ℝ):=hstep.trans_le (min_le_left _ _)
  have hstepr:1/(n:ℝ)<(r:ℝ)-(t:ℝ):=hstep.trans_le (min_le_right _ _)
  obtain ⟨k,hkt,hkt',hk⟩:=actualPalmMarkedMeshCross N n hn0 t ht hN
  have hkl:l<actualPalmMarkedMeshTime n k:=by
    apply NNReal.coe_lt_coe.mp
    have H:(l:ℝ)<(t:ℝ)-1/(n:ℝ):=by linarith
    have hT:1/(n:NNReal)≤t:=by
      apply NNReal.coe_le_coe.mp
      push_cast
      exact (hstepl.trans_le (sub_le_self _ (show 0≤(l:ℝ) from l.2))).le
    have H':((t-1/(n:NNReal):NNReal):ℝ)≤(actualPalmMarkedMeshTime n k:ℝ):=by exact_mod_cast hk
    rw [NNReal.coe_sub hT] at H'
    push_cast at H'
    linarith
  have hkr:actualPalmMarkedMeshTime n (k+1)<r:=by
    apply NNReal.coe_lt_coe.mp
    have H:=actualPalmMarkedMeshTimeStep n k hn0
    have H':(actualPalmMarkedMeshTime n k:ℝ)<(t:ℝ):=by exact_mod_cast hkt
    linarith
  exact ⟨k,hkl,hkt,hkt',hkr⟩

theorem actualPalmMarkedMismatchDetected (a:ActualPalmMarkedRealTimePath) (N:ℕ) (t l r:NNReal)
    (ht:0<t) (hN:t≤N) (hl:l<t) (hr:t<r) (i:Fin 4) (x:Site)
    (hbad:∀v w:NNReal,l<v→v<t→t≤w→w<r→
      actualPalmMarkedJointRegularization a w∈actualPalmMarkedJumpMismatchEvent i x (actualPalmMarkedJointRegularization a v)):
    ∃M:ℕ,a∈actualPalmMarkedEventualMismatchMesh N M i x:=by
  obtain ⟨M,hM⟩:=actualPalmMarkedMeshStraddleEventually N t l r ht hN hl hr
  refine ⟨M,?_⟩
  unfold actualPalmMarkedEventualMismatchMesh
  refine Set.mem_iInter.mpr fun n=>Set.mem_iInter.mpr fun hn=>?_
  obtain ⟨k,hkl,hkt,hkt',hkr⟩:=hM n hn
  unfold actualPalmMarkedMismatchMeshEvent
  exact Set.mem_iUnion.mpr ⟨k,hbad _ _ hkl hkt hkt' hkr⟩

#print axioms actualPalmMarkedMeshStraddleEventually
#print axioms actualPalmMarkedMismatchDetected
end
end ASEPTwoPin
