import ASEPActualPalmMarkedDyadicMeshNoDouble
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmCountSingleIncrementCovariance (c d:ActualPalmCountRegister) (h:c≤d)
    (hs:actualPalmCountTotal d≤actualPalmCountTotal c+1) (i j:Fin 4):
    ((d i:ℝ)-(c i:ℝ))*((d j:ℝ)-(c j:ℝ))=if i=j then (d i:ℝ)-(c i:ℝ) else 0:=by
  rcases actualPalmCountSingleIncrement c d h hs with he|⟨k,hk,_⟩
  · subst d
    simp
  · subst d
    by_cases hi:i=k
    · subst i
      by_cases hj:j=k
      · subst j; simp [actualPalmCountIncrement]
      · simp [actualPalmCountIncrement,hj,Ne.symm hj]
    · by_cases hj:j=k
      · subst j; simp [actualPalmCountIncrement,hi]
      · simp [actualPalmCountIncrement,hi,hj]

def actualPalmMarkedClippedMeshTime (t:NNReal) (n k:ℕ):NNReal:=min t (actualPalmMarkedMeshTime n k)

theorem actualPalmMarkedClippedMeshTimeMono (t:NNReal) (n:ℕ):Monotone (actualPalmMarkedClippedMeshTime t n):=
  fun i j hij=>min_le_min_left _ (actualPalmMarkedMeshTimeMono n hij)

theorem actualPalmMarkedClippedMeshTimeZero (t:NNReal) (n:ℕ):actualPalmMarkedClippedMeshTime t n 0=0:=by
  simp [actualPalmMarkedClippedMeshTime,actualPalmMarkedMeshTime]

theorem actualPalmMarkedClippedMeshTimeEnd (t:NNReal) (N n:ℕ) (hN:t≤N) (hn:0<n):
    actualPalmMarkedClippedMeshTime t n (N*n)=t:=by
  unfold actualPalmMarkedClippedMeshTime actualPalmMarkedMeshTime
  push_cast
  rw [mul_div_cancel_right₀ _ (by positivity:(n:NNReal)≠0),min_eq_left hN]

theorem actualPalmMarkedClippedMeshStepBound (t:NNReal) (n k:ℕ) (hn:0<n):
    0≤(actualPalmMarkedClippedMeshTime t n (k+1):ℝ)-(actualPalmMarkedClippedMeshTime t n k:ℝ)∧
    (actualPalmMarkedClippedMeshTime t n (k+1):ℝ)-(actualPalmMarkedClippedMeshTime t n k:ℝ)≤1/(n:ℝ):=by
  have H:=actualPalmMarkedMeshTimeStep n k hn
  have hm:actualPalmMarkedMeshTime n k≤actualPalmMarkedMeshTime n (k+1):=actualPalmMarkedMeshTimeMono n (Nat.le_succ _)
  have ht:actualPalmMarkedClippedMeshTime t n k≤actualPalmMarkedClippedMeshTime t n (k+1):=actualPalmMarkedClippedMeshTimeMono t n (Nat.le_succ _)
  refine ⟨sub_nonneg.mpr (by exact_mod_cast ht),?_⟩
  unfold actualPalmMarkedClippedMeshTime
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

theorem actualPalmMarkedClippedMeshNoDouble (t:NNReal) (N n k:ℕ)
    (hk:k<N*n) (a:ActualPalmMarkedRealTimePath) (ha:a∉actualPalmMarkedDoubleMeshEvent N n):
    actualPalmCountTotal (actualPalmMarkedCountRegularization a (actualPalmMarkedClippedMeshTime t n (k+1)))≤
      actualPalmCountTotal (actualPalmMarkedCountRegularization a (actualPalmMarkedClippedMeshTime t n k))+1:=by
  have h:actualPalmCountTotal (actualPalmMarkedCountRegularization a (actualPalmMarkedMeshTime n (k+1)))≤
      actualPalmCountTotal (actualPalmMarkedCountRegularization a (actualPalmMarkedMeshTime n k))+1:=by
    by_contra! H
    apply ha
    exact Set.mem_iUnion.mpr ⟨⟨k,hk⟩,by change actualPalmCountTotal (actualPalmMarkedCountRegularization a (actualPalmMarkedMeshTime n k))+2≤actualPalmCountTotal (actualPalmMarkedCountRegularization a (actualPalmMarkedMeshTime n (k+1)));omega⟩
  unfold actualPalmMarkedClippedMeshTime
  rcases le_total t (actualPalmMarkedMeshTime n k) with hle|hle
  · rw [min_eq_left hle,min_eq_left (hle.trans (actualPalmMarkedMeshTimeMono n (Nat.le_succ _)))]
    omega
  · rw [min_eq_right hle]
    exact (Finset.sum_le_sum fun i _=>actualPalmMarkedCountRegularizationMono a (min_le_right _ _) i).trans h

def actualPalmMarkedMeshCountInc (a:ActualPalmMarkedRealTimePath) (t:NNReal) (n k:ℕ) (i:Fin 4):ℝ:=
  (actualPalmMarkedCountRegularization a (actualPalmMarkedClippedMeshTime t n (k+1)) i:ℝ)-
  (actualPalmMarkedCountRegularization a (actualPalmMarkedClippedMeshTime t n k) i:ℝ)

theorem actualPalmMarkedMeshCountIncNonneg (a:ActualPalmMarkedRealTimePath) (t:NNReal) (n k:ℕ) (i:Fin 4):
    0≤actualPalmMarkedMeshCountInc a t n k i:=sub_nonneg.mpr (by exact_mod_cast actualPalmMarkedCountRegularizationMono a (actualPalmMarkedClippedMeshTimeMono t n (Nat.le_succ k)) i)

theorem actualPalmMarkedMeshCountIncSum (a:ActualPalmMarkedRealTimePath) (t:NNReal) (N n:ℕ) (hN:t≤N) (hn:0<n)
    (h0:actualPalmMarkedCountRegularization a 0=0) (i:Fin 4):
    (∑k∈range (N*n),actualPalmMarkedMeshCountInc a t n k i)=(actualPalmMarkedCountRegularization a t i:ℝ):=by
  let f:=fun k:ℕ=>(actualPalmMarkedCountRegularization a (actualPalmMarkedClippedMeshTime t n k) i:ℝ)
  change (∑k∈range (N*n),(f (k+1)-f k))=_
  rw [Finset.sum_range_sub f]
  unfold f
  rw [actualPalmMarkedClippedMeshTimeEnd t N n hN hn,actualPalmMarkedClippedMeshTimeZero,h0]
  simp

theorem actualPalmMarkedMeshCountCovarianceSum (a:ActualPalmMarkedRealTimePath) (t:NNReal) (N n:ℕ) (hN:t≤N) (hn:0<n)
    (h0:actualPalmMarkedCountRegularization a 0=0) (ha:a∉actualPalmMarkedDoubleMeshEvent N n) (i j:Fin 4):
    (∑k∈range (N*n),actualPalmMarkedMeshCountInc a t n k i*actualPalmMarkedMeshCountInc a t n k j)=
      if i=j then (actualPalmMarkedCountRegularization a t i:ℝ) else 0:=by
  have H:∀k∈range (N*n),
      actualPalmMarkedMeshCountInc a t n k i*actualPalmMarkedMeshCountInc a t n k j=
        if i=j then actualPalmMarkedMeshCountInc a t n k i else 0:=by
    intro k hk
    exact actualPalmCountSingleIncrementCovariance _ _
      (actualPalmMarkedCountRegularizationMono a (actualPalmMarkedClippedMeshTimeMono t n (Nat.le_succ k)))
      (actualPalmMarkedClippedMeshNoDouble t N n k (Finset.mem_range.mp hk) a ha) i j
  rw [Finset.sum_congr rfl H]
  split_ifs <;> simp [actualPalmMarkedMeshCountIncSum a t N n hN hn h0 i]

#print axioms actualPalmCountSingleIncrementCovariance
#print axioms actualPalmMarkedClippedMeshTimeMono
#print axioms actualPalmMarkedClippedMeshTimeZero
#print axioms actualPalmMarkedClippedMeshTimeEnd
#print axioms actualPalmMarkedClippedMeshStepBound
#print axioms actualPalmMarkedClippedMeshNoDouble
#print axioms actualPalmMarkedMeshCountIncNonneg
#print axioms actualPalmMarkedMeshCountIncSum
#print axioms actualPalmMarkedMeshCountCovarianceSum
end
end ASEPTwoPin
