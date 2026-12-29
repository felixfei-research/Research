import ASEPActualPalmMarkedIntervalCovariationMajorant
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedLocalizedRawCovarianceIncrement (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (i j:Fin 4) (s t:NNReal) (hst:s≤t)
    (B:Set ActualPalmMarkedRealTimePath) (hB:@MeasurableSet _ (actualPalmMarkedNaturalPast s) B):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    (∫a in B,actualPalmMarkedCompensatedCount p i t a*actualPalmMarkedCompensatedCount p j t a ∂μ)-
    (∫a in B,actualPalmMarkedCompensatedCount p i s a*actualPalmMarkedCompensatedCount p j s a ∂μ)=
    ∫a in B,(actualPalmMarkedCompensatedCount p i t a-actualPalmMarkedCompensatedCount p i s a)*
      (actualPalmMarkedCompensatedCount p j t a-actualPalmMarkedCompensatedCount p j s a) ∂μ:=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let M:=actualPalmMarkedCompensatedCount p i s
  let N:=actualPalmMarkedCompensatedCount p j s
  let M':=actualPalmMarkedCompensatedCount p i t
  let N':=actualPalmMarkedCompensatedCount p j t
  have hM0 (l:Fin 4) (A:Set ActualPalmMarkedRealTimePath) (hA:@MeasurableSet _ (actualPalmMarkedNaturalPast s) A):
      (∫a in A,actualPalmMarkedCompensatedCount p l t a-actualPalmMarkedCompensatedCount p l s a ∂μ)=0:=by
    rw [integral_sub (actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos l t).integrableOn
      (actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos l s).integrableOn]
    exact sub_eq_zero.mpr ((actualPalmMarkedCompensatedCountMartingale ρ hρ hρ1 p hp hpos l).2.2 s t hst A hA)
  exact actualPalmLocalizedMartingaleProductIncrement (actualPalmMarkedNaturalPastLE s) μ M N M' N'
    (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i s) (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j s)
    (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i t) (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j t)
    (actualPalmMarkedCompensatedCountAdapted p i s) (actualPalmMarkedCompensatedCountAdapted p j s)
    ((actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos i t).sub (actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos i s))
    ((actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos j t).sub (actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos j s))
    (hM0 i) (hM0 j) B hB

theorem actualPalmMarkedLocalizedRawCovarianceMesh (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (i j:Fin 4) (s t:NNReal) (hst:s≤t) (N n:ℕ) (hN:t≤N) (hn:0<n)
    (B:Set ActualPalmMarkedRealTimePath) (hB:@MeasurableSet _ (actualPalmMarkedNaturalPast s) B):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    (∫a in B,actualPalmMarkedIntervalCompensatedMeshCovariation p a s t N n i j ∂μ)=
    (∫a in B,actualPalmMarkedCompensatedCount p i t a*actualPalmMarkedCompensatedCount p j t a ∂μ)-
    (∫a in B,actualPalmMarkedCompensatedCount p i s a*actualPalmMarkedCompensatedCount p j s a ∂μ):=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let x:=actualPalmMarkedIntervalMeshTime s t n
  let f:=fun k:ℕ=>∫a in B,actualPalmMarkedCompensatedCount p i (x k) a*actualPalmMarkedCompensatedCount p j (x k) a ∂μ
  unfold actualPalmMarkedIntervalCompensatedMeshCovariation
  rw [integral_finset_sum]
  · have he (k:ℕ):(∫a in B,(actualPalmMarkedCompensatedCount p i (x (k+1)) a-actualPalmMarkedCompensatedCount p i (x k) a)*
        (actualPalmMarkedCompensatedCount p j (x (k+1)) a-actualPalmMarkedCompensatedCount p j (x k) a) ∂μ)=f (k+1)-f k:=by
      have hBk:@MeasurableSet _ (actualPalmMarkedNaturalPast (x k)) B:=actualPalmMarkedNaturalPastMono (actualPalmMarkedIntervalMeshTimeBounds s t hst n k).1 B hB
      exact (actualPalmMarkedLocalizedRawCovarianceIncrement ρ hρ hρ1 p hp hpos i j (x k) (x (k+1)) (actualPalmMarkedIntervalMeshTimeMono s t n (Nat.le_succ k)) B hBk).symm
    change (∑k∈range (N*n),∫a in B,(actualPalmMarkedCompensatedCount p i (x (k+1)) a-actualPalmMarkedCompensatedCount p i (x k) a)*
        (actualPalmMarkedCompensatedCount p j (x (k+1)) a-actualPalmMarkedCompensatedCount p j (x k) a) ∂μ)=_
    simp_rw [he]
    rw [Finset.sum_range_sub]
    unfold f x
    rw [actualPalmMarkedIntervalMeshTimeEnd s t hst N n hN hn,actualPalmMarkedIntervalMeshTimeZero]
  · intro k _
    exact (((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i (x (k+1))).sub (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i (x k))).integrable_mul
      ((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j (x (k+1))).sub (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos j (x k)))).integrableOn

#print axioms actualPalmMarkedLocalizedRawCovarianceIncrement
#print axioms actualPalmMarkedLocalizedRawCovarianceMesh
end
end ASEPTwoPin
