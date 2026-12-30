import ASEP1DActualRankJump
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem finiteRightFutureWindow (J:Finset NNReal) (t:NNReal):
    ∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→∀s∈J,(s≤v↔s≤t):=by
  induction J using Finset.induction_on with
  | empty=>exact ⟨t+1,by simp,fun _ _ _ _ hs=>False.elim (Finset.notMem_empty _ hs)⟩
  | @insert s J hs ih=>
    obtain ⟨r,hr,hJ⟩:=ih
    by_cases hst:t<s
    · refine ⟨min r s,lt_min hr hst,fun v hv hvr u hu=>?_⟩
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact ⟨fun h=>False.elim (not_le.mpr (hvr.trans_le (min_le_right _ _)) h),fun h=>False.elim (not_le.mpr hst h)⟩
      · exact hJ v hv (hvr.trans_le (min_le_left _ _)) u hu
    · refine ⟨r,hr,fun v hv hvr u hu=>?_⟩
      rcases Finset.mem_insert.mp hu with rfl|hu
      · exact ⟨fun _=>le_of_not_gt hst,fun h=>h.trans hv⟩
      · exact hJ v hv hvr u hu
theorem netCurrent_rightConstant (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x:ℤ) (t:NNReal)
    (hf:(cutCrossingTimes S a x (t+1)).Finite):
    ∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualNetCurrent S a x v=actualNetCurrent S a x t:=by
  obtain ⟨r,hr,hJ⟩:=finiteRightFutureWindow hf.toFinset t
  refine ⟨min r (t+1),lt_min hr (by simp),fun v hv hvr=>?_⟩
  rw [netCurrent_restrict S a x (hvr.trans_le (min_le_right _ _)).le hf,
    netCurrent_restrict S a x (by simp) hf]
  apply Finset.sum_congr rfl
  intro s hs
  simp [hJ v hv (hvr.trans_le (min_le_left _ _)) s hs]
theorem rank_rightConstant (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)
    (hX:∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→tagPosition S a v=tagPosition S a t)
    (hζ:∀x:ℤ,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualLabOccupation S a v x=actualLabOccupation S a t x)
    (hf:(cutCrossingTimes S a 0 (t+1)).Finite):
    ∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualOrderRank S a v=actualOrderRank S a t:=by
  obtain ⟨r,hr,hX'⟩:=hX
  obtain ⟨u,hu,hζ'⟩:=labInterval_rightConstant S a 0 (tagPosition S a t) t hζ
  obtain ⟨w,hw,hnet⟩:=netCurrent_rightConstant S a 0 t hf
  refine ⟨min r (min u w),lt_min hr (lt_min hu hw),fun v hv hvr=>?_⟩
  unfold actualOrderRank
  rw [hX' v hv (hvr.trans_le (min_le_left _ _))]
  change labIntervalCount S a 0 (tagPosition S a t) v - actualNetCurrent S a 0 v =
    labIntervalCount S a 0 (tagPosition S a t) t - actualNetCurrent S a 0 t
  rw [hζ' v hv (hvr.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
    hnet v hv (hvr.trans_le ((min_le_right _ _).trans (min_le_right _ _)))]
theorem actualRankLocallyRegAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→∃b,leftConstantAt (actualOrderRank S a) t b) ∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→actualOrderRank S a v=actualOrderRank S a t):=by
  filter_upwards [actualRankJump_formulaAE S hS ρ hρ hρ1 p hp,actualLabLocallyRegAE S hS ρ hρ hρ1 p hp,cutCrossingTimes_finiteAE S hS ρ hρ hρ1 p hp] with a hj hr hf
  exact ⟨fun t ht=>⟨rankBefore S a t,(hj t ht).1⟩,fun t=>rank_rightConstant S a t (hr.2.1 t) (fun x=>hr.2.2.2 x t) (hf 0 (t+1))⟩
#print axioms finiteRightFutureWindow
#print axioms netCurrent_rightConstant
#print axioms rank_rightConstant
#print axioms actualRankLocallyRegAE
end
end ASEP1D
