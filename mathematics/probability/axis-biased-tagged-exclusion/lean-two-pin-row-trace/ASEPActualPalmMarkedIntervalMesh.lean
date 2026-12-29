import ASEPActualPalmMarkedMixedBracketMartingaleScaling
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedIntervalMeshTime (s t:NNReal) (n k:ℕ):NNReal:=max s (actualPalmMarkedClippedMeshTime t n k)

theorem actualPalmMarkedIntervalMeshTimeMono (s t:NNReal) (n:ℕ):Monotone (actualPalmMarkedIntervalMeshTime s t n):=
  fun i j hij=>max_le_max_left _ (actualPalmMarkedClippedMeshTimeMono t n hij)

theorem actualPalmMarkedIntervalMeshTimeZero (s t:NNReal) (n:ℕ):actualPalmMarkedIntervalMeshTime s t n 0=s:=by
  simp [actualPalmMarkedIntervalMeshTime,actualPalmMarkedClippedMeshTimeZero]

theorem actualPalmMarkedIntervalMeshTimeEnd (s t:NNReal) (hst:s≤t) (N n:ℕ) (hN:t≤N) (hn:0<n):
    actualPalmMarkedIntervalMeshTime s t n (N*n)=t:=by
  simp [actualPalmMarkedIntervalMeshTime,actualPalmMarkedClippedMeshTimeEnd t N n hN hn,max_eq_right hst]

theorem actualPalmMarkedIntervalMeshTimeBounds (s t:NNReal) (hst:s≤t) (n k:ℕ):
    s≤actualPalmMarkedIntervalMeshTime s t n k∧actualPalmMarkedIntervalMeshTime s t n k≤t:=⟨le_max_left _ _,max_le hst (min_le_left _ _)⟩

theorem actualPalmMarkedIntervalMeshStepBound (s t:NNReal) (n k:ℕ) (hn:0<n):
    0≤(actualPalmMarkedIntervalMeshTime s t n (k+1):ℝ)-(actualPalmMarkedIntervalMeshTime s t n k:ℝ)∧
    (actualPalmMarkedIntervalMeshTime s t n (k+1):ℝ)-(actualPalmMarkedIntervalMeshTime s t n k:ℝ)≤1/(n:ℝ):=by
  have H:=actualPalmMarkedClippedMeshStepBound t n k hn
  have hm:=actualPalmMarkedClippedMeshTimeMono t n (Nat.le_succ k)
  refine ⟨sub_nonneg.mpr (by exact_mod_cast actualPalmMarkedIntervalMeshTimeMono s t n (Nat.le_succ k)),?_⟩
  unfold actualPalmMarkedIntervalMeshTime
  push_cast
  rcases le_total s (actualPalmMarkedClippedMeshTime t n k) with h|h
  · have h1:(s:ℝ)≤(actualPalmMarkedClippedMeshTime t n k:ℝ):=by exact_mod_cast h
    have h2:(s:ℝ)≤(actualPalmMarkedClippedMeshTime t n (k+1):ℝ):=by exact_mod_cast h.trans hm
    rw [max_eq_right h1,max_eq_right h2];exact H.2
  · have h1:(actualPalmMarkedClippedMeshTime t n k:ℝ)≤(s:ℝ):=by exact_mod_cast h
    rw [max_eq_left h1]
    rcases le_total s (actualPalmMarkedClippedMeshTime t n (k+1)) with h2|h2
    · rw [max_eq_right (show (s:ℝ)≤(actualPalmMarkedClippedMeshTime t n (k+1):ℝ) by exact_mod_cast h2)]
      linarith [H.2]
    · rw [max_eq_left (show (actualPalmMarkedClippedMeshTime t n (k+1):ℝ)≤(s:ℝ) by exact_mod_cast h2),sub_self]
      positivity

theorem actualPalmMarkedIntervalMeshNoDouble (s t:NNReal) (N n k:ℕ)
    (hk:k<N*n) (a:ActualPalmMarkedRealTimePath) (ha:a∉actualPalmMarkedDoubleMeshEvent N n):
    actualPalmCountTotal (actualPalmMarkedCountRegularization a (actualPalmMarkedIntervalMeshTime s t n (k+1)))≤
      actualPalmCountTotal (actualPalmMarkedCountRegularization a (actualPalmMarkedIntervalMeshTime s t n k))+1:=by
  have H:=actualPalmMarkedClippedMeshNoDouble t N n k hk a ha
  unfold actualPalmMarkedIntervalMeshTime
  rcases le_total s (actualPalmMarkedClippedMeshTime t n (k+1)) with h|h
  · rw [max_eq_right h]
    exact H.trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _=>actualPalmMarkedCountRegularizationMono a (le_max_right _ _) i) 1)
  · rw [max_eq_left h,max_eq_left ((actualPalmMarkedClippedMeshTimeMono t n (Nat.le_succ k)).trans h)]
    omega

#print axioms actualPalmMarkedIntervalMeshTimeMono
#print axioms actualPalmMarkedIntervalMeshTimeZero
#print axioms actualPalmMarkedIntervalMeshTimeEnd
#print axioms actualPalmMarkedIntervalMeshTimeBounds
#print axioms actualPalmMarkedIntervalMeshStepBound
#print axioms actualPalmMarkedIntervalMeshNoDouble
end
end ASEPTwoPin
