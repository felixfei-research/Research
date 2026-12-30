import ASEP1DActualIntervalCountJump
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualCurrentConservationAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀x y:ℤ,∀T:NNReal,
      labIntervalCount S a x y T+actualNetCurrent S a y T-actualNetCurrent S a x T=labIntervalCount S a x y 0:=by
  filter_upwards [actualLabJump_leftValueAE S hS ρ hρ hρ1 p hp,actualLabLocallyRegAE S hS ρ hρ hρ1 p hp,cutCrossingTimes_finiteAE S hS ρ hρ hρ1 p hp] with a hj hr hf
  intro x y T
  let f:=labIntervalCount S a x y
  let A:=(hf x T).toFinset
  let B:=(hf y T).toFinset
  let J:=A∪B
  have hL (t:NNReal) (ht:0<t):∀x:ℤ,∃b,leftConstantAt (fun v=>actualLabOccupation S a v x) t b:=by
    intro z;obtain ⟨l,hl,b,hb⟩:=hr.2.2.1 z t ht;exact ⟨b,l,hl,hb⟩
  have hF (t:NNReal) (ht:0<t):∃b,leftConstantAt f t b:=⟨_,labInterval_leftConstant S a x y t ht (hL t ht)⟩
  have hR (t:NNReal):∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→f v=f t:=labInterval_rightConstant S a x y t (fun z=>hr.2.2.2 z t)
  have hdelta (t:NNReal) (ht:0<t):jumpDeltaInt f t=currentAt S a t x-currentAt S a t y:=by
    apply labInterval_jumpDelta S a x y t ht (hL t ht)
    rcases hj t ht with h|⟨z,hz,u,hn,h1,h2,h3,h4⟩
    · exact Or.inl h.2
    · exact Or.inr ⟨u,z,hz,hn,h1,h2,h3⟩
  have hAmem (t:NNReal):t∈A↔t∈cutCrossingTimes S a x T:=Set.Finite.mem_toFinset _
  have hBmem (t:NNReal):t∈B↔t∈cutCrossingTimes S a y T:=Set.Finite.mem_toFinset _
  have hJR (t:NNReal) (ht:t∈J):0<t∧t≤T:=by
    rcases Finset.mem_union.mp ht with ha|hb
    · exact ⟨((hAmem t).mp ha).1,((hAmem t).mp ha).2.1⟩
    · exact ⟨((hBmem t).mp hb).1,((hBmem t).mp hb).2.1⟩
  have hJ (t:NNReal) (htT:t≤T) (hjump:localHasJump f t):t∈J:=by
    have ht:0<t:=by obtain ⟨l,hl,_⟩:=hjump;exact (show 0≤l from bot_le).trans_lt hl
    have hn:jumpDeltaInt f t≠0:=by
      have H: f t≠localLeftValue f t:=(localHasJump_iff_leftValue f t (hF t ht)).mp hjump
      exact sub_ne_zero.mpr H
    rw [hdelta t ht] at hn
    by_cases hx:currentAt S a t x=0
    · have hy:currentAt S a t y≠0:=by omega
      exact Finset.mem_union_right _ ((hBmem t).mpr ((currentAt_crossing_iff S a y T t ht htT).mp hy))
    · exact Finset.mem_union_left _ ((hAmem t).mpr ((currentAt_crossing_iff S a x T t ht htT).mp hx))
  have H:=finiteJumpSumInt f T J hF hR hJ (fun t ht=>(hJR t ht).1) (fun t ht=>(hJR t ht).2)
  have he:(∑t∈J,jumpDeltaInt f t)=∑t∈J,(currentAt S a t x-currentAt S a t y):=
    Finset.sum_congr rfl (fun t ht=>hdelta t (hJR t ht).1)
  rw [he,Finset.sum_sub_distrib] at H
  have hAx:(∑t∈A,currentAt S a t x)=∑t∈J,currentAt S a t x:=by
    apply Finset.sum_subset Finset.subset_union_left
    intro t ht hnot
    by_contra hn
    exact hnot ((hAmem t).mpr ((currentAt_crossing_iff S a x T t (hJR t ht).1 (hJR t ht).2).mp hn))
  have hBy:(∑t∈B,currentAt S a t y)=∑t∈J,currentAt S a t y:=by
    apply Finset.sum_subset Finset.subset_union_right
    intro t ht hnot
    by_contra hn
    exact hnot ((hBmem t).mpr ((currentAt_crossing_iff S a y T t (hJR t ht).1 (hJR t ht).2).mp hn))
  rw [←hAx,←hBy] at H
  have hnx:actualNetCurrent S a x T=∑t∈A,currentAt S a t x:=by unfold actualNetCurrent;rw [dif_pos (hf x T)]
  have hny:actualNetCurrent S a y T=∑t∈B,currentAt S a t y:=by unfold actualNetCurrent;rw [dif_pos (hf y T)]
  rw [hnx,hny]
  change labIntervalCount S a x y T-labIntervalCount S a x y 0=_ at H
  omega
def actualOrderRank (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℤ:=
  labIntervalCount S a 0 (tagPosition S a t) t-actualNetCurrent S a 0 t
def actualAnchoredCurrent (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x:ℤ) (t:NNReal):ℤ:=
  actualNetCurrent S a x t-labIntervalCount S a 0 x 0
def actualCenteredHeight (S:Finset ℤ) (ρ:ℝ) (p:ℤ→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (x:ℤ) (t:NNReal):ℝ:=
  (actualAnchoredCurrent S a x t:ℝ)-ρ*taggedVelocity S ρ p*t+ρ*x
theorem actualRankCurrentAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,actualOrderRank S a t= -actualAnchoredCurrent S a (tagPosition S a t) t:=by
  filter_upwards [actualCurrentConservationAE S hS ρ hρ hρ1 p hp] with a h
  intro t
  have he:=h 0 (tagPosition S a t) t
  unfold actualOrderRank actualAnchoredCurrent
  omega
theorem actualCenteredRankHeightAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa ∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,
      ρ*((tagPosition S a t:ℝ)-taggedVelocity S ρ p*t)=
        (actualOrderRank S a t:ℝ)+actualCenteredHeight S ρ p a (tagPosition S a t) t:=by
  filter_upwards [actualRankCurrentAE S hS ρ hρ hρ1 p hp] with a h
  intro t
  have he:((actualOrderRank S a t:ℤ):ℝ)=-(actualAnchoredCurrent S a (tagPosition S a t) t:ℝ):=by exact_mod_cast h t
  unfold actualCenteredHeight
  rw [he];ring
#print axioms actualCurrentConservationAE
#print axioms actualRankCurrentAE
#print axioms actualCenteredRankHeightAE
end
end ASEP1D
