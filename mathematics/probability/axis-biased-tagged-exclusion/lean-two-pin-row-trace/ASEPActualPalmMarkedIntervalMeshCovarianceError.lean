import ASEPActualPalmMarkedIntervalMeshIncrement
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem actualPalmMarkedIntervalMeshCompensatedCovarianceError (p:Fin 4→ℝ) (hp:∀i,0≤p i) (a:ActualPalmMarkedRealTimePath) (s t:NNReal) (hst:s≤t)
    (N n:ℕ) (hN:t≤N) (hn:0<n) (ha:a∉actualPalmMarkedDoubleMeshEvent N n)
    (i j:Fin 4):
    |(∑k∈range (N*n),(actualPalmMarkedIntervalMeshCountInc a s t n k i-actualPalmMarkedIntervalMeshRateInc p a s t n k i)*
      (actualPalmMarkedIntervalMeshCountInc a s t n k j-actualPalmMarkedIntervalMeshRateInc p a s t n k j))-
      (if i=j then (actualPalmMarkedCountRegularization a t i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ) else 0)|≤
      ((actualPalmMarkedCountRegularization a t i:ℝ)*p j+(actualPalmMarkedCountRegularization a t j:ℝ)*p i+(t:ℝ)*p i*p j)/(n:ℝ):=by
  let x:=fun k=>actualPalmMarkedIntervalMeshCountInc a s t n k i
  let y:=fun k=>actualPalmMarkedIntervalMeshCountInc a s t n k j
  let u:=fun k=>actualPalmMarkedIntervalMeshRateInc p a s t n k i
  let v:=fun k=>actualPalmMarkedIntervalMeshRateInc p a s t n k j
  let S:=range (N*n)
  have hx:∀k,0≤x k:=fun k=>actualPalmMarkedIntervalMeshCountIncNonnegative a s t n k i
  have hy:∀k,0≤y k:=fun k=>actualPalmMarkedIntervalMeshCountIncNonnegative a s t n k j
  have hu:∀k,0≤u k∧u k≤p i/(n:ℝ):=fun k=>actualPalmMarkedIntervalMeshRateIncBounds p hp a s t n k hn i
  have hv:∀k,0≤v k∧v k≤p j/(n:ℝ):=fun k=>actualPalmMarkedIntervalMeshRateIncBounds p hp a s t n k hn j
  have hxy:(∑k∈S,x k*y k)=if i=j then (actualPalmMarkedCountRegularization a t i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ) else 0:=
    actualPalmMarkedIntervalMeshCountCovarianceSum a s t hst N n hN hn ha i j
  have hE:(∑k∈S,(x k-u k)*(y k-v k))-(∑k∈S,x k*y k)=∑k∈S,(-x k*v k-u k*y k+u k*v k):=by
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _;ring
  change |(∑k∈S,(x k-u k)*(y k-v k))-(if i=j then (actualPalmMarkedCountRegularization a t i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ) else 0)| ≤ _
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
      have hxS:(∑k∈S,x k)=(actualPalmMarkedCountRegularization a t i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ):=actualPalmMarkedIntervalMeshCountSum a s t hst N n hN hn i
      have hyS:(∑k∈S,y k)=(actualPalmMarkedCountRegularization a t j:ℝ)-(actualPalmMarkedCountRegularization a s j:ℝ):=actualPalmMarkedIntervalMeshCountSum a s t hst N n hN hn j
      have huS:(∑k∈S,u k)=actualPalmMarkedIntegratedRate p i 0 t a-actualPalmMarkedIntegratedRate p i 0 s a:=actualPalmMarkedIntervalMeshRateSum p a s t hst N n hN hn i
      rw [hxS,hyS,huS]
      have H:=mul_le_mul_of_nonneg_right (actualPalmMarkedIntegratedRateBounds p hp i 0 t a).2 (div_nonneg (hp j) (by positivity:(0:ℝ)≤n))
      have Hi:0≤(actualPalmMarkedCountRegularization a s i:ℝ):=by positivity
      have Hj:0≤(actualPalmMarkedCountRegularization a s j:ℝ):=by positivity
      have Hs: 0≤actualPalmMarkedIntegratedRate p i 0 s a:=(actualPalmMarkedIntegratedRateBounds p hp i 0 s a).1
      have Hx:=mul_le_mul_of_nonneg_right (sub_le_self (actualPalmMarkedCountRegularization a t i:ℝ) Hi) (div_nonneg (hp j) (by positivity:(0:ℝ)≤n))
      have Hy:=mul_le_mul_of_nonneg_right (sub_le_self (actualPalmMarkedCountRegularization a t j:ℝ) Hj) (div_nonneg (hp i) (by positivity:(0:ℝ)≤n))
      have Hu:=mul_le_mul_of_nonneg_right (sub_le_self (actualPalmMarkedIntegratedRate p i 0 t a) Hs) (div_nonneg (hp j) (by positivity:(0:ℝ)≤n))
      calc
        _≤(actualPalmMarkedCountRegularization a t i:ℝ)*(p j/(n:ℝ))+(actualPalmMarkedCountRegularization a t j:ℝ)*(p i/(n:ℝ))+((t:ℝ)*p i)*(p j/(n:ℝ)):=add_le_add (add_le_add Hx Hy) (Hu.trans H)
        _=_:=by ring


#print axioms actualPalmMarkedIntervalMeshCompensatedCovarianceError
end
end ASEPTwoPin
