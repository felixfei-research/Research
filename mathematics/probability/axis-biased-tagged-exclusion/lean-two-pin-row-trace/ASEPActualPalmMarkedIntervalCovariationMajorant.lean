import ASEPActualPalmMarkedIntervalCountQuadraticCovariation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
theorem actualPalmMarkedIntervalCompensatedMeshCovariationBound (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (a:ActualPalmMarkedRealTimePath) (s T:NNReal) (hst:s≤T) (N n:ℕ) (i j:Fin 4) (hN:T≤N) (hn:0<n)
   
    (ha:∀l:Fin 4,∀s:NNReal,actualPalmMarkedAdaptedCumulativeRate p l s a=actualPalmMarkedIntegratedRate p l 0 s a):
    |actualPalmMarkedIntervalCompensatedMeshCovariation p a s T N n i j|≤actualPalmMarkedRawMeshMajorant p T i j a:=by
  rw [actualPalmMarkedIntervalCompensatedMeshCovariationExact p a s T N n i j ha]
  let x:=fun k=>actualPalmMarkedIntervalMeshCountInc a s T n k i
  let y:=fun k=>actualPalmMarkedIntervalMeshCountInc a s T n k j
  let u:=fun k=>actualPalmMarkedIntervalMeshRateInc p a s T n k i
  let v:=fun k=>actualPalmMarkedIntervalMeshRateInc p a s T n k j
  let S:=range (N*n)
  have hx:∀k,0≤x k:=fun k=>actualPalmMarkedIntervalMeshCountIncNonnegative a s T n k i
  have hy:∀k,0≤y k:=fun k=>actualPalmMarkedIntervalMeshCountIncNonnegative a s T n k j
  have hu:∀k,0≤u k:=fun k=>(actualPalmMarkedIntervalMeshRateIncBounds p hp a s T n k hn i).1
  have hv:∀k,0≤v k:=fun k=>(actualPalmMarkedIntervalMeshRateIncBounds p hp a s T n k hn j).1
  change |∑k∈S,(x k-u k)*(y k-v k)|≤_
  calc
    _≤∑k∈S,|(x k-u k)*(y k-v k)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑k∈S,(x k+u k)*(y k+v k):=by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      have h1:|x k-u k|≤x k+u k:=by
        simpa [abs_of_nonneg (hx k),abs_of_nonneg (hu k),abs_neg,sub_eq_add_neg] using abs_add_le (x k) (-u k)
      have h2:|y k-v k|≤y k+v k:=by
        simpa [abs_of_nonneg (hy k),abs_of_nonneg (hv k),abs_neg,sub_eq_add_neg] using abs_add_le (y k) (-v k)
      exact mul_le_mul h1 h2 (abs_nonneg _) (add_nonneg (hx k) (hu k))
    _≤(∑k∈S,(x k+u k))*(∑k∈S,(y k+v k)):=by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l _=>add_nonneg (hy l) (hv l)) hk) (add_nonneg (hx k) (hu k))
    _≤_:=by
      simp only [Finset.sum_add_distrib]
      rw [show ∑k∈S,x k=(actualPalmMarkedCountRegularization a T i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ) from actualPalmMarkedIntervalMeshCountSum a s T hst N n hN hn i,
        show ∑k∈S,y k=(actualPalmMarkedCountRegularization a T j:ℝ)-(actualPalmMarkedCountRegularization a s j:ℝ) from actualPalmMarkedIntervalMeshCountSum a s T hst N n hN hn j,
        show ∑k∈S,u k=actualPalmMarkedIntegratedRate p i 0 T a-actualPalmMarkedIntegratedRate p i 0 s a from actualPalmMarkedIntervalMeshRateSum p a s T hst N n hN hn i,
        show ∑k∈S,v k=actualPalmMarkedIntegratedRate p j 0 T a-actualPalmMarkedIntegratedRate p j 0 s a from actualPalmMarkedIntervalMeshRateSum p a s T hst N n hN hn j]
      unfold actualPalmMarkedRawMeshMajorant
      have Hi:0≤(actualPalmMarkedCountRegularization a T i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ):=sub_nonneg.mpr (by exact_mod_cast actualPalmMarkedCountRegularizationMono a hst i)
      have Hj:0≤(actualPalmMarkedCountRegularization a T j:ℝ)-(actualPalmMarkedCountRegularization a s j:ℝ):=sub_nonneg.mpr (by exact_mod_cast actualPalmMarkedCountRegularizationMono a hst j)
      have HRi:=actualPalmMarkedCumulativeRateIncrementBounds p hp i a s T hst
      have HRj:=actualPalmMarkedCumulativeRateIncrementBounds p hp j a s T hst
      have HLi: (actualPalmMarkedCountRegularization a T i:ℝ)-(actualPalmMarkedCountRegularization a s i:ℝ)+(actualPalmMarkedIntegratedRate p i 0 T a-actualPalmMarkedIntegratedRate p i 0 s a)≤(actualPalmMarkedCountRegularization a T i:ℝ)+(T:ℝ)*p i:=by
        have hN:0≤(actualPalmMarkedCountRegularization a s i:ℝ):=by positivity
        have hR:0≤(s:ℝ)*p i:=mul_nonneg s.2 (hp i)
        linarith only [HRi.2,hN,hR]
      have HLj: (actualPalmMarkedCountRegularization a T j:ℝ)-(actualPalmMarkedCountRegularization a s j:ℝ)+(actualPalmMarkedIntegratedRate p j 0 T a-actualPalmMarkedIntegratedRate p j 0 s a)≤(actualPalmMarkedCountRegularization a T j:ℝ)+(T:ℝ)*p j:=by
        have hN:0≤(actualPalmMarkedCountRegularization a s j:ℝ):=by positivity
        have hR:0≤(s:ℝ)*p j:=mul_nonneg s.2 (hp j)
        linarith only [HRj.2,hN,hR]
      exact mul_le_mul HLi HLj (add_nonneg Hj HRj.1) (add_nonneg (by positivity) (mul_nonneg T.2 (hp i)))

#print axioms actualPalmMarkedIntervalCompensatedMeshCovariationBound
end
end ASEPTwoPin
