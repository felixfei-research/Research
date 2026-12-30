import ASEP1DJumpWeightMeshExact
import ASEP1DRankStepSquareHistory
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def actualRankJumpTimes (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):Set NNReal:=
  {v|v≤t∧localHasJump (actualOrderRank S a) v}
def actualRankJumpWeight (S:Finset ℤ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (ψ:ℤ→ℤ):ℤ:=
  if h:(actualRankJumpTimes S a t).Finite then ∑v∈h.toFinset,if s<v∧v≤t then ψ (jumpDeltaInt (actualOrderRank S a) v) else 0 else 0
theorem actualRankJumpTimes_finiteAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,(actualRankJumpTimes S a t).Finite:=by
  filter_upwards [actualRankLocallyRegAE S hS ρ hρ hρ1 p hp] with a ha
  intro T
  exact localJumps_finite (actualOrderRank S a) (fun t ht=>by obtain ⟨b,l,hl,hb⟩:=ha.1 t ht;exact ⟨l,hl,b,hb⟩) ha.2 T
def actualRankAbsMeshSum (S:Finset ℤ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  ∑i∈Finset.range (n+1),actualRankStepAbs S a (rankMeshTime s (rankMeshWidth s t n) i) (rankMeshWidth s t n)
def actualRankSquareMeshSum (S:Finset ℤ) (s t:NNReal) (n:ℕ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℝ:=
  ∑i∈Finset.range (n+1),(actualRankStepSigned S a (rankMeshTime s (rankMeshWidth s t n) i) (rankMeshWidth s t n))^2
theorem actualRankJumpWeight_mesh_eventuallyExact (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (s t:NNReal) (hst:s≤t):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀ᶠn:ℕ in atTop,
      actualRankAbsMeshSum S s t n a=(actualRankJumpWeight S a s t abs:ℝ)∧
      actualRankSquareMeshSum S s t n a=(actualRankJumpWeight S a s t (fun x=>x^2):ℝ):=by
  filter_upwards [actualRankLocallyRegAE S hS ρ hρ hρ1 p hp,actualRankStepSmallIntervalAE S hS ρ hρ hρ1 p hp,actualRankJumpTimes_finiteAE S hS ρ hρ hρ1 p hp] with a hreg hstep hfin
  let f:=actualOrderRank S a
  let J:Finset NNReal:=(hfin t).toFinset
  have hJ:∀v:NNReal,v≤t→localHasJump f v→v∈J:=fun v hv hj=>Set.Finite.mem_toFinset _ |>.mpr ⟨hv,hj⟩
  have H1:=finiteJumpSet_mesh_transform_eventually f s t hst J hreg.1 hreg.2 hJ abs (abs_zero)
  have H2:=finiteJumpSet_mesh_transform_eventually f s t hst J hreg.1 hreg.2 hJ (fun x=>x^2) (by norm_num)
  obtain ⟨δ,hδ,h⟩:=hstep t
  filter_upwards [H1,H2,rankMeshWidth_small s t hst δ hδ] with n hn1 hn2 hn
  let d:=rankMeshWidth s t n
  let τ:=rankMeshTime s d
  have he:τ (n+1)=t:=rankMeshTime_end s t hst n
  have hh:∀i∈Finset.range (n+1),actualRankStepSigned S a (τ i) d=(f (τ (i+1))-f (τ i):ℤ):=by
    intro i hi
    have hT:τ (i+1)≤t:=by
      rw [←he];unfold τ rankMeshTime;gcongr;exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hs:τ i≤τ (i+1):=by unfold τ;rw [rankMeshTime_succ];exact le_add_of_nonneg_right (zero_le d)
    have hwidth:(τ (i+1):ℝ)-(τ i:ℝ)<δ:=by unfold τ;rw [rankMeshTime_succ,NNReal.coe_add,add_sub_cancel_left];exact hn
    unfold actualRankStepSigned
    change rankStepTest S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (τ i)) (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (τ i+d))=_
    rw [show τ (i+1)=τ i+d from rankMeshTime_succ s d i] at *
    exact h (τ i) (τ i+d) hs hT hwidth
  have habs:∀i∈Finset.range (n+1),actualRankStepAbs S a (τ i) d=((|(f (τ (i+1))-f (τ i):ℤ)|:ℤ):ℝ):=by
    intro i hi
    change |actualRankStepSigned S a (τ i) d|=_
    rw [hh i hi,Int.cast_abs]
  have hsq:∀i∈Finset.range (n+1),(actualRankStepSigned S a (τ i) d)^2=((((f (τ (i+1))-f (τ i):ℤ)^2):ℤ):ℝ):=by
    intro i hi;rw [hh i hi,Int.cast_pow]
  refine ⟨?_,?_⟩
  · change (∑i∈Finset.range (n+1),actualRankStepAbs S a (τ i) d)=_
    rw [Finset.sum_congr rfl habs,←Int.cast_sum]
    change ((∑ i∈Finset.range (n+1),|f (τ (i+1))-f (τ i)|:ℤ):ℝ)=_
    rw [hn1]
    unfold actualRankJumpWeight
    rw [dif_pos (hfin t)]
  · change (∑i∈Finset.range (n+1),(actualRankStepSigned S a (τ i) d)^2)=_
    rw [Finset.sum_congr rfl hsq,←Int.cast_sum]
    change ((∑ i∈Finset.range (n+1),(f (τ (i+1))-f (τ i))^2:ℤ):ℝ)=_
    rw [hn2]
    unfold actualRankJumpWeight
    rw [dif_pos (hfin t)]
#print axioms actualRankJumpTimes_finiteAE
#print axioms actualRankJumpWeight_mesh_eventuallyExact
end
end ASEP1D
