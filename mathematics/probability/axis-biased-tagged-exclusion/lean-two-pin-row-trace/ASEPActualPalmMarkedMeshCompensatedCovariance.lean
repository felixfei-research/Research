import ASEPActualPalmMarkedMeshCountCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedMeshRateInc (p:Fin 4→ℝ) (a:ActualPalmMarkedRealTimePath) (t:NNReal) (n k:ℕ) (i:Fin 4):ℝ:=
  actualPalmMarkedIntegratedRate p i 0 (actualPalmMarkedClippedMeshTime t n (k+1)) a-
  actualPalmMarkedIntegratedRate p i 0 (actualPalmMarkedClippedMeshTime t n k) a

theorem actualPalmMarkedMeshRateIncBounds (p:Fin 4→ℝ) (hp:∀i,0≤p i) (a:ActualPalmMarkedRealTimePath) (t:NNReal)
    (n k:ℕ) (hn:0<n) (i:Fin 4):
    0≤actualPalmMarkedMeshRateInc p a t n k i∧actualPalmMarkedMeshRateInc p a t n k i≤p i/(n:ℝ):=by
  let s:=actualPalmMarkedClippedMeshTime t n k
  let u:=actualPalmMarkedClippedMeshTime t n (k+1)
  have hsu:s≤u:=actualPalmMarkedClippedMeshTimeMono t n (Nat.le_succ _)
  let d:=u-s
  have he:s+d=u:=add_tsub_cancel_of_le hsu
  have hR:=actualPalmMarkedIntegratedRateAdd p hp i s d a
  rw [he] at hR
  have hE:actualPalmMarkedMeshRateInc p a t n k i=actualPalmMarkedIntegratedRate p i s d a:=by
    unfold actualPalmMarkedMeshRateInc;change actualPalmMarkedIntegratedRate p i 0 u a-actualPalmMarkedIntegratedRate p i 0 s a=_
    linarith
  rw [hE]
  have H:=actualPalmMarkedIntegratedRateBounds p hp i s d a
  refine ⟨H.1,H.2.trans ?_⟩
  have hd:(d:ℝ)≤1/(n:ℝ):=by
    unfold d
    rw [NNReal.coe_sub hsu]
    exact (actualPalmMarkedClippedMeshStepBound t n k hn).2
  calc
    _≤(1/(n:ℝ))*p i:=mul_le_mul_of_nonneg_right hd (hp i)
    _=_:=by ring

theorem actualPalmMarkedMeshRateIncSum (p:Fin 4→ℝ) (a:ActualPalmMarkedRealTimePath) (t:NNReal) (N n:ℕ) (hN:t≤N) (hn:0<n)
    (i:Fin 4):
    (∑k∈range (N*n),actualPalmMarkedMeshRateInc p a t n k i)=actualPalmMarkedIntegratedRate p i 0 t a:=by
  let f:=fun k:ℕ=>actualPalmMarkedIntegratedRate p i 0 (actualPalmMarkedClippedMeshTime t n k) a
  change (∑k∈range (N*n),(f (k+1)-f k))=_
  rw [Finset.sum_range_sub f]
  unfold f
  rw [actualPalmMarkedClippedMeshTimeEnd t N n hN hn,actualPalmMarkedClippedMeshTimeZero]
  simp [actualPalmMarkedIntegratedRate]

theorem actualPalmMarkedMeshCompensatedCovarianceError (p:Fin 4→ℝ) (hp:∀i,0≤p i) (a:ActualPalmMarkedRealTimePath) (t:NNReal)
    (N n:ℕ) (hN:t≤N) (hn:0<n) (h0:actualPalmMarkedCountRegularization a 0=0) (ha:a∉actualPalmMarkedDoubleMeshEvent N n)
    (i j:Fin 4):
    |(∑k∈range (N*n),(actualPalmMarkedMeshCountInc a t n k i-actualPalmMarkedMeshRateInc p a t n k i)*
      (actualPalmMarkedMeshCountInc a t n k j-actualPalmMarkedMeshRateInc p a t n k j))-
      (if i=j then (actualPalmMarkedCountRegularization a t i:ℝ) else 0)|≤
      ((actualPalmMarkedCountRegularization a t i:ℝ)*p j+(actualPalmMarkedCountRegularization a t j:ℝ)*p i+(t:ℝ)*p i*p j)/(n:ℝ):=by
  let x:=fun k=>actualPalmMarkedMeshCountInc a t n k i
  let y:=fun k=>actualPalmMarkedMeshCountInc a t n k j
  let u:=fun k=>actualPalmMarkedMeshRateInc p a t n k i
  let v:=fun k=>actualPalmMarkedMeshRateInc p a t n k j
  let S:=range (N*n)
  have hx:∀k,0≤x k:=fun k=>actualPalmMarkedMeshCountIncNonneg a t n k i
  have hy:∀k,0≤y k:=fun k=>actualPalmMarkedMeshCountIncNonneg a t n k j
  have hu:∀k,0≤u k∧u k≤p i/(n:ℝ):=fun k=>actualPalmMarkedMeshRateIncBounds p hp a t n k hn i
  have hv:∀k,0≤v k∧v k≤p j/(n:ℝ):=fun k=>actualPalmMarkedMeshRateIncBounds p hp a t n k hn j
  have hxy:(∑k∈S,x k*y k)=if i=j then (actualPalmMarkedCountRegularization a t i:ℝ) else 0:=
    actualPalmMarkedMeshCountCovarianceSum a t N n hN hn h0 ha i j
  have hE:(∑k∈S,(x k-u k)*(y k-v k))-(∑k∈S,x k*y k)=∑k∈S,(-x k*v k-u k*y k+u k*v k):=by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _;ring
  change |(∑k∈S,(x k-u k)*(y k-v k))-(if i=j then (actualPalmMarkedCountRegularization a t i:ℝ) else 0)| ≤ _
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
      have hxS:(∑k∈S,x k)=(actualPalmMarkedCountRegularization a t i:ℝ):=actualPalmMarkedMeshCountIncSum a t N n hN hn h0 i
      have hyS:(∑k∈S,y k)=(actualPalmMarkedCountRegularization a t j:ℝ):=actualPalmMarkedMeshCountIncSum a t N n hN hn h0 j
      have huS:(∑k∈S,u k)=actualPalmMarkedIntegratedRate p i 0 t a:=actualPalmMarkedMeshRateIncSum p a t N n hN hn i
      rw [hxS,hyS,huS]
      have H:=mul_le_mul_of_nonneg_right (actualPalmMarkedIntegratedRateBounds p hp i 0 t a).2 (div_nonneg (hp j) (by positivity:(0:ℝ)≤n))
      calc
        _≤_+_+((t:ℝ)*p i)*(p j/(n:ℝ)):=add_le_add_left H _
        _=_:=by ring

#print axioms actualPalmMarkedMeshRateIncBounds
#print axioms actualPalmMarkedMeshRateIncSum
#print axioms actualPalmMarkedMeshCompensatedCovarianceError
end
end ASEPTwoPin
