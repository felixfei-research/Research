import ASEPFiniteRangeMarkedMeshCountCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedMeshRateInc (D:Finset Site) (p:Site→ℝ) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal) (n k:ℕ) (i:{z:Site // z∈D}):ℝ:=
  asepFiniteRangeMarkedIntegratedRate D p i 0 (asepFiniteRangeMarkedClippedMeshTime D t n (k+1)) a-
  asepFiniteRangeMarkedIntegratedRate D p i 0 (asepFiniteRangeMarkedClippedMeshTime D t n k) a

theorem asepFiniteRangeMarkedMeshRateIncBounds (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal)
    (n k:ℕ) (hn:0<n) (i:{z:Site // z∈D}):
    0≤asepFiniteRangeMarkedMeshRateInc D p a t n k i∧asepFiniteRangeMarkedMeshRateInc D p a t n k i≤p i/(n:ℝ):=by
  let s:=asepFiniteRangeMarkedClippedMeshTime D t n k
  let u:=asepFiniteRangeMarkedClippedMeshTime D t n (k+1)
  have hsu:s≤u:=asepFiniteRangeMarkedClippedMeshTimeMono D t n (Nat.le_succ _)
  let d:=u-s
  have he:s+d=u:=add_tsub_cancel_of_le hsu
  have hR:=asepFiniteRangeMarkedIntegratedRateAdd D p hp i s d a
  rw [he] at hR
  have hE:asepFiniteRangeMarkedMeshRateInc D p a t n k i=asepFiniteRangeMarkedIntegratedRate D p i s d a:=by
    unfold asepFiniteRangeMarkedMeshRateInc;change asepFiniteRangeMarkedIntegratedRate D p i 0 u a-asepFiniteRangeMarkedIntegratedRate D p i 0 s a=_
    linarith
  rw [hE]
  have H:=asepFiniteRangeMarkedIntegratedRateBounds D p hp i s d a
  refine ⟨H.1,H.2.trans ?_⟩
  have hd:(d:ℝ)≤1/(n:ℝ):=by
    unfold d
    rw [NNReal.coe_sub hsu]
    exact (asepFiniteRangeMarkedClippedMeshStepBound D t n k hn).2
  calc
    _≤(1/(n:ℝ))*p i:=mul_le_mul_of_nonneg_right hd (hp i)
    _=_:=by ring

theorem asepFiniteRangeMarkedMeshRateIncSum (D:Finset Site) (p:Site→ℝ) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal) (N n:ℕ) (hN:t≤N) (hn:0<n)
    (i:{z:Site // z∈D}):
    (∑k∈range (N*n),asepFiniteRangeMarkedMeshRateInc D p a t n k i)=asepFiniteRangeMarkedIntegratedRate D p i 0 t a:=by
  let f:=fun k:ℕ=>asepFiniteRangeMarkedIntegratedRate D p i 0 (asepFiniteRangeMarkedClippedMeshTime D t n k) a
  change (∑k∈range (N*n),(f (k+1)-f k))=_
  rw [Finset.sum_range_sub f]
  unfold f
  rw [asepFiniteRangeMarkedClippedMeshTimeEnd D t N n hN hn,asepFiniteRangeMarkedClippedMeshTimeZero D]
  simp [asepFiniteRangeMarkedIntegratedRate]

theorem asepFiniteRangeMarkedMeshCompensatedCovarianceError (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal)
    (N n:ℕ) (hN:t≤N) (hn:0<n) (h0:asepFiniteRangeMarkedCountRegularization D a 0=0) (ha:a∉asepFiniteRangeMarkedDoubleMeshEvent D N n)
    (i j:{z:Site // z∈D}):
    |(∑k∈range (N*n),(asepFiniteRangeMarkedMeshCountInc D a t n k i-asepFiniteRangeMarkedMeshRateInc D p a t n k i)*
      (asepFiniteRangeMarkedMeshCountInc D a t n k j-asepFiniteRangeMarkedMeshRateInc D p a t n k j))-
      (if i=j then (asepFiniteRangeMarkedCountRegularization D a t i:ℝ) else 0)|≤
      ((asepFiniteRangeMarkedCountRegularization D a t i:ℝ)*p j+(asepFiniteRangeMarkedCountRegularization D a t j:ℝ)*p i+(t:ℝ)*p i*p j)/(n:ℝ):=by
  let x:=fun k=>asepFiniteRangeMarkedMeshCountInc D a t n k i
  let y:=fun k=>asepFiniteRangeMarkedMeshCountInc D a t n k j
  let u:=fun k=>asepFiniteRangeMarkedMeshRateInc D p a t n k i
  let v:=fun k=>asepFiniteRangeMarkedMeshRateInc D p a t n k j
  let S:=range (N*n)
  have hx:∀k,0≤x k:=fun k=>asepFiniteRangeMarkedMeshCountIncNonneg D a t n k i
  have hy:∀k,0≤y k:=fun k=>asepFiniteRangeMarkedMeshCountIncNonneg D a t n k j
  have hu:∀k,0≤u k∧u k≤p i/(n:ℝ):=fun k=>asepFiniteRangeMarkedMeshRateIncBounds D p hp a t n k hn i
  have hv:∀k,0≤v k∧v k≤p j/(n:ℝ):=fun k=>asepFiniteRangeMarkedMeshRateIncBounds D p hp a t n k hn j
  have hxy:(∑k∈S,x k*y k)=if i=j then (asepFiniteRangeMarkedCountRegularization D a t i:ℝ) else 0:=
    asepFiniteRangeMarkedMeshCountCovarianceSum D a t N n hN hn h0 ha i j
  have hE:(∑k∈S,(x k-u k)*(y k-v k))-(∑k∈S,x k*y k)=∑k∈S,(-x k*v k-u k*y k+u k*v k):=by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _;ring
  change |(∑k∈S,(x k-u k)*(y k-v k))-(if i=j then (asepFiniteRangeMarkedCountRegularization D a t i:ℝ) else 0)| ≤ _
  rw [←hxy,hE]
  calc
    _≤∑k∈S,|-x k*v k-u k*y k+u k*v k|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑k∈S,(x k*(p j/(n:ℝ))+y k*(p i/(n:ℝ))+u k*(p j/(n:ℝ))):=by
      apply Finset.sum_le_sum
      intro k _
      have H:=abs_add_le (-x k*v k-u k*y k) (u k*v k)

      have H1:0≤x k*v k:=mul_nonneg (hx k) (hv k).1
      have H2:0≤u k*y k:=mul_nonneg (hu k).1 (hy k)
      have H3:0≤u k*v k:=mul_nonneg (hu k).1 (hv k).1
      have H':|-x k*v k-u k*y k|≤x k*v k+u k*y k:=by
        have HH:=abs_add_le (-(x k*v k)) (-(u k*y k))
        rwa [abs_neg,abs_neg,abs_of_nonneg H1,abs_of_nonneg H2,←sub_eq_add_neg,←neg_mul] at HH
      rw [abs_of_nonneg H3] at H
      calc
        _≤x k*v k+u k*y k+u k*v k:=H.trans (add_le_add_right H' _)
        _≤_:=add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hv k).2 (hx k))
          (by rw [mul_comm (u k) (y k)];exact mul_le_mul_of_nonneg_left (hu k).2 (hy k)))
          (mul_le_mul_of_nonneg_left (hv k).2 (hu k).1)
    _=(∑k∈S,x k)*(p j/(n:ℝ))+(∑k∈S,y k)*(p i/(n:ℝ))+(∑k∈S,u k)*(p j/(n:ℝ)):=by
      simp only [Finset.sum_add_distrib,Finset.sum_mul]
    _≤_:=by
      have hxS:(∑k∈S,x k)=(asepFiniteRangeMarkedCountRegularization D a t i:ℝ):=asepFiniteRangeMarkedMeshCountIncSum D a t N n hN hn h0 i
      have hyS:(∑k∈S,y k)=(asepFiniteRangeMarkedCountRegularization D a t j:ℝ):=asepFiniteRangeMarkedMeshCountIncSum D a t N n hN hn h0 j
      have huS:(∑k∈S,u k)=asepFiniteRangeMarkedIntegratedRate D p i 0 t a:=asepFiniteRangeMarkedMeshRateIncSum D p a t N n hN hn i
      rw [hxS,hyS,huS]
      have H:=mul_le_mul_of_nonneg_right (asepFiniteRangeMarkedIntegratedRateBounds D p hp i 0 t a).2 (div_nonneg (hp j) (by positivity:(0:ℝ)≤n))
      calc
        _≤_+_+((t:ℝ)*p i)*(p j/(n:ℝ)):=add_le_add_left H _
        _=_:=by ring

#print axioms asepFiniteRangeMarkedMeshRateIncBounds
#print axioms asepFiniteRangeMarkedMeshRateIncSum
#print axioms asepFiniteRangeMarkedMeshCompensatedCovarianceError
end
end ASEPTwoPin
