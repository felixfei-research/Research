import ASEP1DTagArrowCount
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def actualTagArrowJumpTimes (S:Finset ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):Set NNReal:=
  {v|v≤t∧localHasJump (tagArrowCount S i a) v}
def actualTagArrowScore (S:Finset ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (v:NNReal):ℝ:=
  tagArrowCount S i a v-localLeftValue (tagArrowCount S i a) v
def actualTagArrowWeightedCount (S:Finset ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (g:NNReal→ℝ):ℝ:=
  if h:(actualTagArrowJumpTimes S i a t).Finite then ∑v∈h.toFinset,if s<v∧v≤t then localLeftValue g v*actualTagArrowScore S i a v else 0 else 0
def actualTagArrowWeightedPartition (S:Finset ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (g:NNReal→ℝ) (n:ℕ):ℝ:=
  ∑j∈Finset.range (n+1),g (rankMeshTime s (rankMeshWidth s t n) j)*actualTagArrowCount S i a (rankMeshTime s (rankMeshWidth s t n) j) (rankMeshTime s (rankMeshWidth s t n) (j+1))
theorem actualTagArrowWeightedPartition_eventuallyExact (S:Finset ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (hst:s≤t) (g:NNReal→ℝ)
    (hF1:∀v:NNReal,0<v→∃r,leftConstantAt (tagArrowCount S i a) v r)
    (hF2:∀v:NNReal,∃r:NNReal,v<r∧∀u:NNReal,v≤u→u<r→tagArrowCount S i a u=tagArrowCount S i a v)
    (hG1:∀t:NNReal,0<t→∃b,leftConstantAt g t b)
    (hG2:∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→g v=g t):
    ∀ᶠn:ℕ in atTop,actualTagArrowWeightedPartition S i a s t g n=actualTagArrowWeightedCount S i a s t g:=by
  let f:=tagArrowCount S i a
  have hf:(actualTagArrowJumpTimes S i a t).Finite:=localJumps_finite f (fun t ht=>by obtain ⟨b,l,hl,hb⟩:=hF1 t ht;exact ⟨l,hl,b,hb⟩) hF2 t
  let J:Finset NNReal:=hf.toFinset
  have hJ:∀v:NNReal,v∈J↔v≤t∧localHasJump f v:=fun v=>Set.Finite.mem_toFinset hf
  have H:=weightedPairMesh_eventuallyExact f g s t hst hF1 hF2 hG1 hG2 J hJ (fun x y:ℝ=>y-x) (fun x=>sub_self x)
  filter_upwards [H] with n hn
  unfold actualTagArrowWeightedPartition actualTagArrowWeightedCount
  rw [dif_pos hf]
  exact hn
theorem actualTagArrowCount_nonneg (S:Finset ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (hst:s≤t):
    0≤actualTagArrowCount S i a s t:=sub_nonneg.mpr (tagArrowCount_monotone S i a hst)
theorem actualTagArrowWeightedPartition_bound (S:Finset ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (hst:s≤t) (g:NNReal→ℝ) (C:ℝ) (hg:∀v,|g v|≤C) (n:ℕ):
    |actualTagArrowWeightedPartition S i a s t g n|≤C*actualTagArrowCount S i a s t:=by
  let τ:=rankMeshTime s (rankMeshWidth s t n)
  have hτ:Monotone τ:=by intro i j hij;unfold τ rankMeshTime;gcongr
  have he:τ (n+1)=t:=rankMeshTime_end s t hst n
  have h0:τ 0=s:=by simp [τ,rankMeshTime]
  unfold actualTagArrowWeightedPartition
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑j∈Finset.range (n+1),C*actualTagArrowCount S i a (τ j) (τ (j+1)):=by
      apply Finset.sum_le_sum;intro j hj
      rw [abs_mul,abs_of_nonneg (actualTagArrowCount_nonneg S i a _ _ (hτ (Nat.le_succ j)))]
      exact mul_le_mul_of_nonneg_right (hg _) (actualTagArrowCount_nonneg S i a _ _ (hτ (Nat.le_succ j)))
    _=_:=by
      rw [←Finset.mul_sum]
      unfold actualTagArrowCount
      rw [Finset.sum_range_sub (fun j=>tagArrowCount S i a (τ j)) (n+1),he,h0]
#print axioms actualTagArrowWeightedPartition_eventuallyExact
#print axioms actualTagArrowCount_nonneg
#print axioms actualTagArrowWeightedPartition_bound
end
end ASEP1D
