import ASEPFiniteRangeMarkedRegularizedDoubleGrid
import ASEPActualPalmMarkedMeshJumpDetection
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedDoubleJumpMeshEventually (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (N:ℕ) (t:NNReal)
    (ht:0<t) (hN:t≤N) (u:NNReal) (hu:u<t) (c:(ASEPFiniteRangeCountRegister D))
    (hc:∀v:NNReal,u<v→v<t→asepFiniteRangeMarkedCountRegularization D a v=c)
    (hjump:asepFiniteRangeCountTotal D c+2≤asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a t)):
    ∃M:ℕ,∀n:ℕ,M≤n→a∈asepFiniteRangeMarkedDoubleMeshEvent D N n:=by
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
  unfold asepFiniteRangeMarkedDoubleMeshEvent
  refine Set.mem_iUnion.mpr ⟨k,?_⟩
  change asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a (actualPalmMarkedMeshTime n k))+2≤_
  rw [hc _ hku hk]
  apply hjump.trans
  unfold asepFiniteRangeCountTotal
  exact Finset.sum_le_sum fun i _=>asepFiniteRangeMarkedCountRegularizationMono D a hk' i

#print axioms asepFiniteRangeMarkedDoubleJumpMeshEventually
end
end ASEPTwoPin
