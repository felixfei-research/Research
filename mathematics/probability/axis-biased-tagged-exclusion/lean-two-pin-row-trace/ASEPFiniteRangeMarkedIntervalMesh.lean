import ASEPFiniteRangeMarkedRawBracketScaling
import ASEPActualPalmMarkedLocalizedRawCovarianceMesh
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedIntervalMeshTime (D:Finset Site) (s t:NNReal) (n k:ℕ):NNReal:=max s (asepFiniteRangeMarkedClippedMeshTime D t n k)

theorem asepFiniteRangeMarkedIntervalMeshTimeMono (D:Finset Site) (s t:NNReal) (n:ℕ):Monotone (asepFiniteRangeMarkedIntervalMeshTime D s t n):=
  fun i j hij=>max_le_max_left _ (asepFiniteRangeMarkedClippedMeshTimeMono D t n hij)

theorem asepFiniteRangeMarkedIntervalMeshTimeZero (D:Finset Site) (s t:NNReal) (n:ℕ):asepFiniteRangeMarkedIntervalMeshTime D s t n 0=s:=by
  simp [asepFiniteRangeMarkedIntervalMeshTime,asepFiniteRangeMarkedClippedMeshTimeZero]

theorem asepFiniteRangeMarkedIntervalMeshTimeEnd (D:Finset Site) (s t:NNReal) (hst:s≤t) (N n:ℕ) (hN:t≤N) (hn:0<n):
    asepFiniteRangeMarkedIntervalMeshTime D s t n (N*n)=t:=by
  simp [asepFiniteRangeMarkedIntervalMeshTime,asepFiniteRangeMarkedClippedMeshTimeEnd D t N n hN hn,max_eq_right hst]

theorem asepFiniteRangeMarkedIntervalMeshTimeBounds (D:Finset Site) (s t:NNReal) (hst:s≤t) (n k:ℕ):
    s≤asepFiniteRangeMarkedIntervalMeshTime D s t n k∧asepFiniteRangeMarkedIntervalMeshTime D s t n k≤t:=⟨le_max_left _ _,max_le hst (min_le_left _ _)⟩

theorem asepFiniteRangeMarkedIntervalMeshStepBound (D:Finset Site) (s t:NNReal) (n k:ℕ) (hn:0<n):
    0≤(asepFiniteRangeMarkedIntervalMeshTime D s t n (k+1):ℝ)-(asepFiniteRangeMarkedIntervalMeshTime D s t n k:ℝ)∧
    (asepFiniteRangeMarkedIntervalMeshTime D s t n (k+1):ℝ)-(asepFiniteRangeMarkedIntervalMeshTime D s t n k:ℝ)≤1/(n:ℝ):=by
  have H:=asepFiniteRangeMarkedClippedMeshStepBound D t n k hn
  have hm:=asepFiniteRangeMarkedClippedMeshTimeMono D t n (Nat.le_succ k)
  refine ⟨sub_nonneg.mpr (by exact_mod_cast asepFiniteRangeMarkedIntervalMeshTimeMono D s t n (Nat.le_succ k)),?_⟩
  unfold asepFiniteRangeMarkedIntervalMeshTime
  push_cast
  rcases le_total s (asepFiniteRangeMarkedClippedMeshTime D t n k) with h|h
  · have h1:(s:ℝ)≤(asepFiniteRangeMarkedClippedMeshTime D t n k:ℝ):=by exact_mod_cast h
    have h2:(s:ℝ)≤(asepFiniteRangeMarkedClippedMeshTime D t n (k+1):ℝ):=by exact_mod_cast h.trans hm
    rw [max_eq_right h1,max_eq_right h2];exact H.2
  · have h1:(asepFiniteRangeMarkedClippedMeshTime D t n k:ℝ)≤(s:ℝ):=by exact_mod_cast h
    rw [max_eq_left h1]
    rcases le_total s (asepFiniteRangeMarkedClippedMeshTime D t n (k+1)) with h2|h2
    · rw [max_eq_right (show (s:ℝ)≤(asepFiniteRangeMarkedClippedMeshTime D t n (k+1):ℝ) by exact_mod_cast h2)]
      linarith [H.2]
    · rw [max_eq_left (show (asepFiniteRangeMarkedClippedMeshTime D t n (k+1):ℝ)≤(s:ℝ) by exact_mod_cast h2),sub_self]
      positivity

theorem asepFiniteRangeMarkedIntervalMeshNoDouble (D:Finset Site) (s t:NNReal) (N n k:ℕ)
    (hk:k<N*n) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (ha:a∉asepFiniteRangeMarkedDoubleMeshEvent D N n):
    asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a (asepFiniteRangeMarkedIntervalMeshTime D s t n (k+1)))≤
      asepFiniteRangeCountTotal D (asepFiniteRangeMarkedCountRegularization D a (asepFiniteRangeMarkedIntervalMeshTime D s t n k))+1:=by
  have H:=asepFiniteRangeMarkedClippedMeshNoDouble D t N n k hk a ha
  unfold asepFiniteRangeMarkedIntervalMeshTime
  rcases le_total s (asepFiniteRangeMarkedClippedMeshTime D t n (k+1)) with h|h
  · rw [max_eq_right h]
    exact H.trans (Nat.add_le_add_right (Finset.sum_le_sum fun i _=>asepFiniteRangeMarkedCountRegularizationMono D a (le_max_right _ _) i) 1)
  · rw [max_eq_left h,max_eq_left ((asepFiniteRangeMarkedClippedMeshTimeMono D t n (Nat.le_succ k)).trans h)]
    omega

#print axioms asepFiniteRangeMarkedIntervalMeshTimeMono
#print axioms asepFiniteRangeMarkedIntervalMeshTimeZero
#print axioms asepFiniteRangeMarkedIntervalMeshTimeEnd
#print axioms asepFiniteRangeMarkedIntervalMeshTimeBounds
#print axioms asepFiniteRangeMarkedIntervalMeshStepBound
#print axioms asepFiniteRangeMarkedIntervalMeshNoDouble
end
end ASEPTwoPin
