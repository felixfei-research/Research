import ASEPActualPalmMarkedIntervalMesh
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedIntervalMeshCountInc (a:ActualPalmMarkedRealTimePath) (s t:NNReal) (n k:ℕ) (i:Fin 4):ℝ:=
  (actualPalmMarkedCountRegularization a (actualPalmMarkedIntervalMeshTime s t n (k+1)) i:ℝ)-
  (actualPalmMarkedCountRegularization a (actualPalmMarkedIntervalMeshTime s t n k) i:ℝ)

def actualPalmMarkedIntervalMeshRateInc (p:Fin 4→ℝ) (a:ActualPalmMarkedRealTimePath) (s t:NNReal) (n k:ℕ) (i:Fin 4):ℝ:=
  actualPalmMarkedIntegratedRate p i 0 (actualPalmMarkedIntervalMeshTime s t n (k+1)) a-
  actualPalmMarkedIntegratedRate p i 0 (actualPalmMarkedIntervalMeshTime s t n k) a

theorem actualPalmMarkedIntervalMeshCountIncNonnegative (a:ActualPalmMarkedRealTimePath) (s t:NNReal) (n k:ℕ) (i:Fin 4):
    0≤actualPalmMarkedIntervalMeshCountInc a s t n k i:=sub_nonneg.mpr (by exact_mod_cast actualPalmMarkedCountRegularizationMono a (actualPalmMarkedIntervalMeshTimeMono s t n (Nat.le_succ k)) i)

theorem actualPalmMarkedIntervalMeshRateIncBounds (p:Fin 4→ℝ) (hp:∀i,0≤p i) (a:ActualPalmMarkedRealTimePath) (s t:NNReal) (n k:ℕ) (hn:0<n) (i:Fin 4):
    0≤actualPalmMarkedIntervalMeshRateInc p a s t n k i∧actualPalmMarkedIntervalMeshRateInc p a s t n k i≤p i/(n:ℝ):=by
  let x:=actualPalmMarkedIntervalMeshTime s t n k
  let u:=actualPalmMarkedIntervalMeshTime s t n (k+1)
  have hxu:x≤u:=actualPalmMarkedIntervalMeshTimeMono s t n (Nat.le_succ _)
  let d:=u-x
  have he:x+d=u:=add_tsub_cancel_of_le hxu
  have hR:=actualPalmMarkedIntegratedRateAdd p hp i x d a
  rw [he] at hR
  have hE:actualPalmMarkedIntervalMeshRateInc p a s t n k i=actualPalmMarkedIntegratedRate p i x d a:=by
    change actualPalmMarkedIntegratedRate p i 0 u a-actualPalmMarkedIntegratedRate p i 0 x a=_
    linarith
  rw [hE]
  have H:=actualPalmMarkedIntegratedRateBounds p hp i x d a
  refine ⟨H.1,H.2.trans ?_⟩
  have hd:(d:ℝ)≤1/(n:ℝ):=by
    unfold d
    rw [NNReal.coe_sub hxu]
    exact (actualPalmMarkedIntervalMeshStepBound s t n k hn).2
  exact (mul_le_mul_of_nonneg_right hd (hp i)).trans_eq (by ring)

theorem actualPalmMarkedIntervalMeshCountSum (a:ActualPalmMarkedRealTimePath) (s t:NNReal) (hst:s≤t) (N n:ℕ) (hN:t≤N) (hn:0<n) (i:Fin 4):
    (∑k∈range (N*n),actualPalmMarkedIntervalMeshCountInc a s t n k i)=
      (actualPalmMarkedCountRegularization a t i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ):=by
  let f:=fun k:ℕ=>(actualPalmMarkedCountRegularization a (actualPalmMarkedIntervalMeshTime s t n k) i:ℝ)
  change (∑k∈range (N*n),(f (k+1)-f k))=_
  rw [Finset.sum_range_sub f]
  unfold f
  rw [actualPalmMarkedIntervalMeshTimeEnd s t hst N n hN hn,actualPalmMarkedIntervalMeshTimeZero]

theorem actualPalmMarkedIntervalMeshRateSum (p:Fin 4→ℝ) (a:ActualPalmMarkedRealTimePath) (s t:NNReal) (hst:s≤t) (N n:ℕ) (hN:t≤N) (hn:0<n) (i:Fin 4):
    (∑k∈range (N*n),actualPalmMarkedIntervalMeshRateInc p a s t n k i)=
      actualPalmMarkedIntegratedRate p i 0 t a-actualPalmMarkedIntegratedRate p i 0 s a:=by
  let f:=fun k:ℕ=>actualPalmMarkedIntegratedRate p i 0 (actualPalmMarkedIntervalMeshTime s t n k) a
  change (∑k∈range (N*n),(f (k+1)-f k))=_
  rw [Finset.sum_range_sub f]
  unfold f
  rw [actualPalmMarkedIntervalMeshTimeEnd s t hst N n hN hn,actualPalmMarkedIntervalMeshTimeZero]

theorem actualPalmMarkedIntervalMeshCountCovarianceSum (a:ActualPalmMarkedRealTimePath) (s t:NNReal) (hst:s≤t) (N n:ℕ) (hN:t≤N) (hn:0<n)
    (ha:a∉actualPalmMarkedDoubleMeshEvent N n) (i j:Fin 4):
    (∑k∈range (N*n),actualPalmMarkedIntervalMeshCountInc a s t n k i*actualPalmMarkedIntervalMeshCountInc a s t n k j)=
      if i=j then (actualPalmMarkedCountRegularization a t i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ) else 0:=by
  have H:∀k∈range (N*n),
      actualPalmMarkedIntervalMeshCountInc a s t n k i*actualPalmMarkedIntervalMeshCountInc a s t n k j=
        if i=j then actualPalmMarkedIntervalMeshCountInc a s t n k i else 0:=by
    intro k hk
    exact actualPalmCountSingleIncrementCovariance _ _
      (actualPalmMarkedCountRegularizationMono a (actualPalmMarkedIntervalMeshTimeMono s t n (Nat.le_succ k)))
      (actualPalmMarkedIntervalMeshNoDouble s t N n k (Finset.mem_range.mp hk) a ha) i j
  rw [Finset.sum_congr rfl H]
  split_ifs <;> simp [actualPalmMarkedIntervalMeshCountSum a s t hst N n hN hn i]

#print axioms actualPalmMarkedIntervalMeshCountIncNonnegative
#print axioms actualPalmMarkedIntervalMeshRateIncBounds
#print axioms actualPalmMarkedIntervalMeshCountSum
#print axioms actualPalmMarkedIntervalMeshRateSum
#print axioms actualPalmMarkedIntervalMeshCountCovarianceSum
end
end ASEPTwoPin
