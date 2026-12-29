import ASEPFiniteRangeMarkedIntervalMesh
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedIntervalMeshCountInc (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (s t:NNReal) (n k:ℕ) (i:{z:Site // z∈D}):ℝ:=
  (asepFiniteRangeMarkedCountRegularization D a (asepFiniteRangeMarkedIntervalMeshTime D s t n (k+1)) i:ℝ)-
  (asepFiniteRangeMarkedCountRegularization D a (asepFiniteRangeMarkedIntervalMeshTime D s t n k) i:ℝ)

def asepFiniteRangeMarkedIntervalMeshRateInc (D:Finset Site) (p:Site→ℝ) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (s t:NNReal) (n k:ℕ) (i:{z:Site // z∈D}):ℝ:=
  asepFiniteRangeMarkedIntegratedRate D p i 0 (asepFiniteRangeMarkedIntervalMeshTime D s t n (k+1)) a-
  asepFiniteRangeMarkedIntegratedRate D p i 0 (asepFiniteRangeMarkedIntervalMeshTime D s t n k) a

theorem asepFiniteRangeMarkedIntervalMeshCountIncNonnegative (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (s t:NNReal) (n k:ℕ) (i:{z:Site // z∈D}):
    0≤asepFiniteRangeMarkedIntervalMeshCountInc D a s t n k i:=sub_nonneg.mpr (by exact_mod_cast asepFiniteRangeMarkedCountRegularizationMono D a (asepFiniteRangeMarkedIntervalMeshTimeMono D s t n (Nat.le_succ k)) i)

theorem asepFiniteRangeMarkedIntervalMeshRateIncBounds (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (s t:NNReal) (n k:ℕ) (hn:0<n) (i:{z:Site // z∈D}):
    0≤asepFiniteRangeMarkedIntervalMeshRateInc D p a s t n k i∧asepFiniteRangeMarkedIntervalMeshRateInc D p a s t n k i≤p i/(n:ℝ):=by
  let x:=asepFiniteRangeMarkedIntervalMeshTime D s t n k
  let u:=asepFiniteRangeMarkedIntervalMeshTime D s t n (k+1)
  have hxu:x≤u:=asepFiniteRangeMarkedIntervalMeshTimeMono D s t n (Nat.le_succ _)
  let d:=u-x
  have he:x+d=u:=add_tsub_cancel_of_le hxu
  have hR:=asepFiniteRangeMarkedIntegratedRateAdd D p hp i x d a
  rw [he] at hR
  have hE:asepFiniteRangeMarkedIntervalMeshRateInc D p a s t n k i=asepFiniteRangeMarkedIntegratedRate D p i x d a:=by
    change asepFiniteRangeMarkedIntegratedRate D p i 0 u a-asepFiniteRangeMarkedIntegratedRate D p i 0 x a=_
    linarith
  rw [hE]
  have H:=asepFiniteRangeMarkedIntegratedRateBounds D p hp i x d a
  refine ⟨H.1,H.2.trans ?_⟩
  have hd:(d:ℝ)≤1/(n:ℝ):=by
    unfold d
    rw [NNReal.coe_sub hxu]
    exact (asepFiniteRangeMarkedIntervalMeshStepBound D s t n k hn).2
  exact (mul_le_mul_of_nonneg_right hd (hp i)).trans_eq (by ring)

theorem asepFiniteRangeMarkedIntervalMeshCountSum (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (s t:NNReal) (hst:s≤t) (N n:ℕ) (hN:t≤N) (hn:0<n) (i:{z:Site // z∈D}):
    (∑k∈range (N*n),asepFiniteRangeMarkedIntervalMeshCountInc D a s t n k i)=
      (asepFiniteRangeMarkedCountRegularization D a t i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ):=by
  let f:=fun k:ℕ=>(asepFiniteRangeMarkedCountRegularization D a (asepFiniteRangeMarkedIntervalMeshTime D s t n k) i:ℝ)
  change (∑k∈range (N*n),(f (k+1)-f k))=_
  rw [Finset.sum_range_sub f]
  unfold f
  rw [asepFiniteRangeMarkedIntervalMeshTimeEnd D s t hst N n hN hn,asepFiniteRangeMarkedIntervalMeshTimeZero]

theorem asepFiniteRangeMarkedIntervalMeshRateSum (D:Finset Site) (p:Site→ℝ) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (s t:NNReal) (hst:s≤t) (N n:ℕ) (hN:t≤N) (hn:0<n) (i:{z:Site // z∈D}):
    (∑k∈range (N*n),asepFiniteRangeMarkedIntervalMeshRateInc D p a s t n k i)=
      asepFiniteRangeMarkedIntegratedRate D p i 0 t a-asepFiniteRangeMarkedIntegratedRate D p i 0 s a:=by
  let f:=fun k:ℕ=>asepFiniteRangeMarkedIntegratedRate D p i 0 (asepFiniteRangeMarkedIntervalMeshTime D s t n k) a
  change (∑k∈range (N*n),(f (k+1)-f k))=_
  rw [Finset.sum_range_sub f]
  unfold f
  rw [asepFiniteRangeMarkedIntervalMeshTimeEnd D s t hst N n hN hn,asepFiniteRangeMarkedIntervalMeshTimeZero]

theorem asepFiniteRangeMarkedIntervalMeshCountCovarianceSum (D:Finset Site) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (s t:NNReal) (hst:s≤t) (N n:ℕ) (hN:t≤N) (hn:0<n)
    (ha:a∉asepFiniteRangeMarkedDoubleMeshEvent D N n) (i j:{z:Site // z∈D}):
    (∑k∈range (N*n),asepFiniteRangeMarkedIntervalMeshCountInc D a s t n k i*asepFiniteRangeMarkedIntervalMeshCountInc D a s t n k j)=
      if i=j then (asepFiniteRangeMarkedCountRegularization D a t i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ) else 0:=by
  have H:∀k∈range (N*n),
      asepFiniteRangeMarkedIntervalMeshCountInc D a s t n k i*asepFiniteRangeMarkedIntervalMeshCountInc D a s t n k j=
        if i=j then asepFiniteRangeMarkedIntervalMeshCountInc D a s t n k i else 0:=by
    intro k hk
    exact asepFiniteRangeCountSingleIncrementCovariance D _ _
      (asepFiniteRangeMarkedCountRegularizationMono D a (asepFiniteRangeMarkedIntervalMeshTimeMono D s t n (Nat.le_succ k)))
      (asepFiniteRangeMarkedIntervalMeshNoDouble D s t N n k (Finset.mem_range.mp hk) a ha) i j
  rw [Finset.sum_congr rfl H]
  split_ifs <;> simp [asepFiniteRangeMarkedIntervalMeshCountSum D a s t hst N n hN hn i]

#print axioms asepFiniteRangeMarkedIntervalMeshCountIncNonnegative
#print axioms asepFiniteRangeMarkedIntervalMeshRateIncBounds
#print axioms asepFiniteRangeMarkedIntervalMeshCountSum
#print axioms asepFiniteRangeMarkedIntervalMeshRateSum
#print axioms asepFiniteRangeMarkedIntervalMeshCountCovarianceSum
end
end ASEPTwoPin
