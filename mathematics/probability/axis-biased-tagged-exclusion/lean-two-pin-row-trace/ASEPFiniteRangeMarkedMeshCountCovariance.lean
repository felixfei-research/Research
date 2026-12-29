import ASEPFiniteRangeMarkedDyadicMeshNoDouble
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeCountSingleIncrementCovariance (D:Finset Site) (c d:(ASEPFiniteRangeCountRegister D)) (h:c≤d)
    (hs:asepFiniteRangeCountTotal D d≤asepFiniteRangeCountTotal D c+1) (i j:{z:Site // z∈D}):
    ((d i:ℝ)-(c i:ℝ))*((d j:ℝ)-(c j:ℝ))=if i=j then (d i:ℝ)-(c i:ℝ) else 0:=by
  rcases asepFiniteRangeCountSingleIncrement D c d h hs with he|⟨k,hk,_⟩
  · subst d
    simp
  · subst d
    by_cases hi:i=k
    · subst i
      by_cases hj:j=k
      · subst j; simp [asepFiniteRangeCountIncrementSubtype]
      · simp [asepFiniteRangeCountIncrementSubtype,hj,Ne.symm hj]
    · by_cases hj:j=k
      · subst j; simp [asepFiniteRangeCountIncrementSubtype,hi]
      · simp [asepFiniteRangeCountIncrementSubtype,hi,hj]

def asepFiniteRangeMarkedClippedMeshTime (D:Finset Site) (t:NNReal) (n k:ℕ):NNReal:=min t (actualPalmMarkedMeshTime n k)

theorem asepFiniteRangeMarkedClippedMeshTimeMono (D:Finset Site) (t:NNReal) (n:ℕ):Monotone (asepFiniteRangeMarkedClippedMeshTime D t n):=
  fun i j hij=>min_le_min_left _ (actualPalmMarkedMeshTimeMono n hij)

theorem asepFiniteRangeMarkedClippedMeshTimeZero (D:Finset Site) (t:NNReal) (n:ℕ):asepFiniteRangeMarkedClippedMeshTime D t n 0=0:=by
  simp [asepFiniteRangeMarkedClippedMeshTime,actualPalmMarkedMeshTime]

theorem asepFiniteRangeMarkedClippedMeshTimeEnd (D:Finset Site) (t:NNReal) (N n:ℕ) (hN:t≤N) (hn:0<n):
    asepFiniteRangeMarkedClippedMeshTime D t n (N*n)=t:=by
  unfold asepFiniteRangeMarkedClippedMeshTime actualPalmMarkedMeshTime
  push_cast
  rw [mul_div_cancel_right₀ _ (by positivity:(n:NNReal)≠0),min_eq_left hN]

theorem asepFiniteRangeMarkedClippedMeshStepBound (D:Finset Site) (t:NNReal) (n k:ℕ) (hn:0<n):
    0≤(asepFiniteRangeMarkedClippedMeshTime D t n (k+1):ℝ)-(asepFiniteRangeMarkedClippedMeshTime D t n k:ℝ)∧
    (asepFiniteRangeMarkedClippedMeshTime D t n (k+1):ℝ)-(asepFiniteRangeMarkedClippedMeshTime D t n k:ℝ)≤1/(n:ℝ):=by
  have H:=actualPalmMarkedMeshTimeStep n k hn
  have hm:actualPalmMarkedMeshTime n k≤actualPalmMarkedMeshTime n (k+1):=actualPalmMarkedMeshTimeMono n (Nat.le_succ _)
  have ht:asepFiniteRangeMarkedClippedMeshTime D t n k≤asepFiniteRangeMarkedClippedMeshTime D t n (k+1):=asepFiniteRangeMarkedClippedMeshTimeMono D t n (Nat.le_succ _)
  refine ⟨sub_nonneg.mpr (by exact_mod_cast ht),?_⟩
  unfold asepFiniteRangeMarkedClippedMeshTime
  push_cast
  rw [←H]
  rcases le_total t (actualPalmMarkedMeshTime n k) with h|h
  · have h1:(t:ℝ)≤(actualPalmMarkedMeshTime n k:ℝ):=by exact_mod_cast h
    have h2:(t:ℝ)≤(actualPalmMarkedMeshTime n (k+1):ℝ):=by exact_mod_cast h.trans hm
    rw [min_eq_left h2,min_eq_left h1,sub_self]
    exact sub_nonneg.mpr (by exact_mod_cast hm)
  · have h1:(actualPalmMarkedMeshTime n k:ℝ)≤(t:ℝ):=by exact_mod_cast h
    rw [min_eq_right h1]
    exact sub_le_sub_right (min_le_right _ _) _

theorem asepFiniteRangeMarkedClippedMeshNoDouble (D:Finset Site) (t:NNReal) (N n k:ℕ)
    (hk:k<N*n) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (ha:a∉asepFiniteRangeMarkedDoubleMeshEvent D N n):
    asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a (asepFiniteRangeMarkedClippedMeshTime D t n (k+1)))≤
      asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a (asepFiniteRangeMarkedClippedMeshTime D t n k))+1:=by
  have h:asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a (actualPalmMarkedMeshTime n (k+1)))≤
      asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a (actualPalmMarkedMeshTime n k))+1:=by
    by_contra! H
    apply ha
    exact Set.mem_iUnion.mpr ⟨⟨k,hk⟩,by change asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a (actualPalmMarkedMeshTime n k))+2≤asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a (actualPalmMarkedMeshTime n (k+1)));omega⟩
  unfold asepFiniteRangeMarkedClippedMeshTime
  rcases le_total t (actualPalmMarkedMeshTime n k) with hle|hle
  · rw [min_eq_left hle,min_eq_left (hle.trans (actualPalmMarkedMeshTimeMono n (Nat.le_succ _)))]
    omega
  · rw [min_eq_right hle]
    exact (Finset.sum_le_sum fun i _=>asepFiniteRangeMarkedCountRegularizationMono D a (min_le_right _ _) i).trans h

def asepFiniteRangeMarkedMeshCountInc (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal) (n k:ℕ) (i:{z:Site // z∈D}):ℝ:=
  (asepFiniteRangeMarkedCountRegularization D a (asepFiniteRangeMarkedClippedMeshTime D t n (k+1)) i:ℝ)-
  (asepFiniteRangeMarkedCountRegularization D a (asepFiniteRangeMarkedClippedMeshTime D t n k) i:ℝ)

theorem asepFiniteRangeMarkedMeshCountIncNonneg (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal) (n k:ℕ) (i:{z:Site // z∈D}):
    0≤asepFiniteRangeMarkedMeshCountInc D a t n k i:=sub_nonneg.mpr (by exact_mod_cast asepFiniteRangeMarkedCountRegularizationMono D a (asepFiniteRangeMarkedClippedMeshTimeMono D t n (Nat.le_succ k)) i)

theorem asepFiniteRangeMarkedMeshCountIncSum (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal) (N n:ℕ) (hN:t≤N) (hn:0<n)
    (h0:asepFiniteRangeMarkedCountRegularization D a 0=0) (i:{z:Site // z∈D}):
    (∑k∈range (N*n),asepFiniteRangeMarkedMeshCountInc D a t n k i)=(asepFiniteRangeMarkedCountRegularization D a t i:ℝ):=by
  let f:=fun k:ℕ=>(asepFiniteRangeMarkedCountRegularization D a (asepFiniteRangeMarkedClippedMeshTime D t n k) i:ℝ)
  change (∑k∈range (N*n),(f (k+1)-f k))=_
  rw [Finset.sum_range_sub f]
  unfold f
  rw [asepFiniteRangeMarkedClippedMeshTimeEnd D t N n hN hn,asepFiniteRangeMarkedClippedMeshTimeZero D,h0]
  simp

theorem asepFiniteRangeMarkedMeshCountCovarianceSum (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal) (N n:ℕ) (hN:t≤N) (hn:0<n)
    (h0:asepFiniteRangeMarkedCountRegularization D a 0=0) (ha:a∉asepFiniteRangeMarkedDoubleMeshEvent D N n) (i j:{z:Site // z∈D}):
    (∑k∈range (N*n),asepFiniteRangeMarkedMeshCountInc D a t n k i*asepFiniteRangeMarkedMeshCountInc D a t n k j)=
      if i=j then (asepFiniteRangeMarkedCountRegularization D a t i:ℝ) else 0:=by
  have H:∀k∈range (N*n),
      asepFiniteRangeMarkedMeshCountInc D a t n k i*asepFiniteRangeMarkedMeshCountInc D a t n k j=
        if i=j then asepFiniteRangeMarkedMeshCountInc D a t n k i else 0:=by
    intro k hk
    exact asepFiniteRangeCountSingleIncrementCovariance D _ _
      (asepFiniteRangeMarkedCountRegularizationMono D a (asepFiniteRangeMarkedClippedMeshTimeMono D t n (Nat.le_succ k)))
      (asepFiniteRangeMarkedClippedMeshNoDouble D t N n k (Finset.mem_range.mp hk) a ha) i j
  rw [Finset.sum_congr rfl H]
  split_ifs <;> simp [asepFiniteRangeMarkedMeshCountIncSum D a t N n hN hn h0 i]

#print axioms asepFiniteRangeCountSingleIncrementCovariance
#print axioms asepFiniteRangeMarkedClippedMeshTimeMono
#print axioms asepFiniteRangeMarkedClippedMeshTimeZero
#print axioms asepFiniteRangeMarkedClippedMeshTimeEnd
#print axioms asepFiniteRangeMarkedClippedMeshStepBound
#print axioms asepFiniteRangeMarkedClippedMeshNoDouble
#print axioms asepFiniteRangeMarkedMeshCountIncNonneg
#print axioms asepFiniteRangeMarkedMeshCountIncSum
#print axioms asepFiniteRangeMarkedMeshCountCovarianceSum
end
end ASEPTwoPin
