import ASEP1DLabFieldCompensation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def labCurrentSupport (S V:Finset ℤ):Finset ℤ:=V.biUnion (cutArrowCandidates S)
def labCurrentField (S V:Finset ℤ) (w:ℤ→ℝ) (u z:ℤ):ℝ:=
  if z∈S then labCutArrowCoefficient V w u z else 0
theorem labCurrentField_support (S V:Finset ℤ) (w:ℤ→ℝ):
    ∀u∉labCurrentSupport S V,∀z,labCurrentField S V w u z=0:=by
  intro u hu z
  unfold labCurrentField
  split_ifs with hz
  · unfold labCutArrowCoefficient
    apply Finset.sum_eq_zero
    intro k hk
    have he:jumpCurrent k u (u+z)=0:=by
      by_contra h
      exact hu (Finset.mem_biUnion.mpr ⟨k,hk,crossing_source_candidate S k u z hz h⟩)
    rw [he,Int.cast_zero,mul_zero]
  · rfl
theorem labCurrentField_bound (S V:Finset ℤ) (w:ℤ→ℝ) (u z:ℤ):
    |labCurrentField S V w u z|≤∑k∈V,|w k|:=by
  unfold labCurrentField
  split_ifs with hz
  · unfold labCutArrowCoefficient
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro k hk
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    rw [jumpCurrent_crossing_sign]
    split_ifs <;> norm_num
  · rw [abs_zero]
    exact Finset.sum_nonneg fun _ _=>abs_nonneg _
def actualWeightedCurrent (S V:Finset ℤ) (w:ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  ∑k∈V,w k*(actualNetCurrent S a k t:ℝ)
theorem labCurrentFieldAt_sum (S V:Finset ℤ) (w:ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:NNReal):
    labFieldAt S (labCurrentField S V w) a v=∑k∈V,w k*(currentAt S a v k:ℝ):=by
  by_cases h:∃r:ℤ×ℤ,legalArrowAt S a v r.1 r.2
  · obtain ⟨⟨u,z⟩,H⟩:=h
    rw [labFieldAt_legal S _ _ _ u z H]
    unfold labCurrentField
    rw [if_pos H.1]
    unfold labCutArrowCoefficient
    exact Finset.sum_congr rfl fun k hk=>by rw [currentAt_legal S a v k u z H]
  · unfold labFieldAt
    rw [dif_neg h]
    symm
    apply Finset.sum_eq_zero
    intro k hk
    unfold currentAt
    rw [dif_neg h,Int.cast_zero,mul_zero]
theorem actualWeightedCurrent_totalAE (S V:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z) (w:ℤ→ℝ):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,
      actualWeightedCurrent S V w a t=labFieldJumpTotal S (labCurrentSupport S V) (labCurrentField S V w) a 0 t:=by
  filter_upwards [labFieldJumpTimes_finiteAE S hS ρ hρ hρ1 p hp,cutCrossingTimes_finiteAE S hS ρ hρ hρ1 p hp] with a hf hc
  intro t
  let D:=labCurrentSupport S V
  let A:=(hf D t).toFinset
  have hA:∀v∈A,0<v∧v≤t:=fun v hv=>⟨((Set.Finite.mem_toFinset _).mp hv).1,((Set.Finite.mem_toFinset _).mp hv).2.1⟩
  have hsub(k:ℤ)(hk:k∈V):(hc k t).toFinset⊆A:=by
    intro v hv
    obtain ⟨hv0,hvt,u,z,hleg,hcross⟩:=(Set.Finite.mem_toFinset _).mp hv
    have hU:u∈D:=Finset.mem_biUnion.mpr ⟨k,hk,crossing_source_candidate S k u z hleg.1 hcross⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨hv0,hvt,u,hU,z,hleg⟩
  have hzero(k:ℤ)(hk:k∈V)(v:NNReal)(hv:v∈A)(hn:v∉(hc k t).toFinset):currentAt S a v k=0:=by
    by_contra H
    exact hn ((Set.Finite.mem_toFinset _).mpr ((currentAt_crossing_iff S a k t v (hA v hv).1 (hA v hv).2).mp H))
  unfold actualWeightedCurrent labFieldJumpTotal
  rw [dif_pos (hf D t)]
  change (∑k∈V,w k*(actualNetCurrent S a k t:ℝ))=∑v∈A,if 0<v∧v≤t then labFieldAt S (labCurrentField S V w) a v else 0
  have H(k:ℤ)(hk:k∈V):w k*(actualNetCurrent S a k t:ℝ)=∑v∈A,w k*(currentAt S a v k:ℝ):=by
    unfold actualNetCurrent
    rw [dif_pos (hc k t)]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_subset (hsub k hk)
    intro v hv hn
    rw [hzero k hk v hv hn,Int.cast_zero,mul_zero]
  rw [Finset.sum_congr rfl H,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  rw [if_pos (hA v hv),labCurrentFieldAt_sum]
#print axioms labCurrentField_support
#print axioms labCurrentField_bound
#print axioms labCurrentFieldAt_sum
#print axioms actualWeightedCurrent_totalAE
end
end ASEP1D
