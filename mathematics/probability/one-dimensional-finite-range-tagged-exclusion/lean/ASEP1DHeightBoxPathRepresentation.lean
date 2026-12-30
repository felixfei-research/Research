import ASEP1DHeightBoxMartingale
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
def heightBoxPhysicalAverage (S V:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ) (N:ℕ) (y:ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  ∑k∈V,heightBoxWeight N y k*actualCenteredHeight S ρ p a k t
theorem heightBox_currentAt_representation (S V:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))
    (hF:∀t:NNReal,(labFieldJumpTimes S (labCurrentSupport S V) a t).Finite)
    (hc:∀k t,(cutCrossingTimes S a k t).Finite) (T t:NNReal) (ht:t≤T) (k:ℤ) (hk:k∈V):
    (actualNetCurrent S a k t:ℝ)=∑v∈(hF T).toFinset,if v≤t then (currentAt S a v k:ℝ) else 0 :=by
  let A:=(hF T).toFinset
  have hA:∀v∈A,0<v∧v≤T:=fun v hv=>⟨((Set.Finite.mem_toFinset _).mp hv).1,((Set.Finite.mem_toFinset _).mp hv).2.1⟩
  have hsub:(hc k t).toFinset⊆A:=by
    intro v hv
    obtain ⟨hv0,hvt,u,z,hleg,hcross⟩:=(Set.Finite.mem_toFinset _).mp hv
    exact (Set.Finite.mem_toFinset _).mpr ⟨hv0,hvt.trans ht,u,Finset.mem_biUnion.mpr ⟨k,hk,crossing_source_candidate S k u z hleg.1 hcross⟩,z,hleg⟩
  unfold actualNetCurrent
  rw [dif_pos (hc k t)]
  push_cast
  calc
    _=∑v∈(hc k t).toFinset,if v≤t then (currentAt S a v k:ℝ) else 0:=by
      apply Finset.sum_congr rfl
      intro v hv
      rw [if_pos ((Set.Finite.mem_toFinset _).mp hv).2.1]
    _=_:=by
      apply Finset.sum_subset hsub
      intro v hv hn
      split_ifs with hvt
      · have hz:currentAt S a v k=0:=by
          by_contra H
          exact hn ((Set.Finite.mem_toFinset _).mpr ((currentAt_crossing_iff S a k t v (hA v hv).1 hvt).mp H))
        simp [hz]
      · rfl
theorem heightBox_movingJumpTotal_expand (S V:Finset ℤ) (N:ℕ) (y:NNReal→ℝ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (T:NNReal)
    (hf:(labFieldJumpTimes S (labCurrentSupport S V) a T).Finite):
    labMovingFieldTotal S (labCurrentSupport S V) (heightMovingField S V N y) a T=
      ∑k∈V,∑v∈hf.toFinset,heightBoxWeight N (y v) k*(currentAt S a v k:ℝ):=by
  unfold labMovingFieldTotal
  rw [dif_pos hf,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  exact labCurrentFieldAt_sum S V (heightBoxWeight N (y v)) a v
#print axioms heightBox_currentAt_representation
#print axioms heightBox_movingJumpTotal_expand
end
end ASEP1D
