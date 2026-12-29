import ASEPFiniteRangeMarkedIntervalCovariationMajorant
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedLocalizedRawCovarianceIncrement (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i)  (i j:{z:Site // z∈D}) (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    (∫a in B,asepFiniteRangeMarkedCompensatedCount D p i t a*asepFiniteRangeMarkedCompensatedCount D p j t a ∂μ)-
    (∫a in B,asepFiniteRangeMarkedCompensatedCount D p i s a*asepFiniteRangeMarkedCompensatedCount D p j s a ∂μ)=
    ∫a in B,(asepFiniteRangeMarkedCompensatedCount D p i t a-asepFiniteRangeMarkedCompensatedCount D p i s a)*
      (asepFiniteRangeMarkedCompensatedCount D p j t a-asepFiniteRangeMarkedCompensatedCount D p j s a) ∂μ:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedCompensatedCount D p i s
  let N:=asepFiniteRangeMarkedCompensatedCount D p j s
  let M':=asepFiniteRangeMarkedCompensatedCount D p i t
  let N':=asepFiniteRangeMarkedCompensatedCount D p j t
  have hM0 (l:{z:Site // z∈D}) (A:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hA:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) A):
      (∫a in A,asepFiniteRangeMarkedCompensatedCount D p l t a-asepFiniteRangeMarkedCompensatedCount D p l s a ∂μ)=0:=by
    rw [integral_sub (asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp l t).integrableOn
      (asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp l s).integrableOn]
    exact sub_eq_zero.mpr ((asepFiniteRangeMarkedCompensatedCountMartingale D ρ hρ hρ1 p hp l).2.2 s t hst A hA)
  exact actualPalmLocalizedMartingaleProductIncrement (asepFiniteRangeMarkedNaturalPastLE D s) μ M N M' N'
    (asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i s) (asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp j s)
    (asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i t) (asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp j t)
    (asepFiniteRangeMarkedCompensatedCountAdapted D p i s) (asepFiniteRangeMarkedCompensatedCountAdapted D p j s)
    ((asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp i t).sub (asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp i s))
    ((asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp j t).sub (asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp j s))
    (hM0 i) (hM0 j) B hB

theorem asepFiniteRangeMarkedLocalizedRawCovarianceMesh (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i)  (i j:{z:Site // z∈D}) (s t:NNReal) (hst:s≤t) (N n:ℕ) (hN:t≤N) (hn:0<n)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    (∫a in B,asepFiniteRangeMarkedIntervalCompensatedMeshCovariation D p a s t N n i j ∂μ)=
    (∫a in B,asepFiniteRangeMarkedCompensatedCount D p i t a*asepFiniteRangeMarkedCompensatedCount D p j t a ∂μ)-
    (∫a in B,asepFiniteRangeMarkedCompensatedCount D p i s a*asepFiniteRangeMarkedCompensatedCount D p j s a ∂μ):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let x:=asepFiniteRangeMarkedIntervalMeshTime D s t n
  let f:=fun k:ℕ=>∫a in B,asepFiniteRangeMarkedCompensatedCount D p i (x k) a*asepFiniteRangeMarkedCompensatedCount D p j (x k) a ∂μ
  unfold asepFiniteRangeMarkedIntervalCompensatedMeshCovariation
  rw [integral_finset_sum]
  · have he (k:ℕ):(∫a in B,(asepFiniteRangeMarkedCompensatedCount D p i (x (k+1)) a-asepFiniteRangeMarkedCompensatedCount D p i (x k) a)*
        (asepFiniteRangeMarkedCompensatedCount D p j (x (k+1)) a-asepFiniteRangeMarkedCompensatedCount D p j (x k) a) ∂μ)=f (k+1)-f k:=by
      have hBk:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D (x k)) B:=asepFiniteRangeMarkedNaturalPastMono D (asepFiniteRangeMarkedIntervalMeshTimeBounds D s t hst n k).1 B hB
      exact (asepFiniteRangeMarkedLocalizedRawCovarianceIncrement D ρ hρ hρ1 p hp i j (x k) (x (k+1)) (asepFiniteRangeMarkedIntervalMeshTimeMono D s t n (Nat.le_succ k)) B hBk).symm
    change (∑k∈range (N*n),∫a in B,(asepFiniteRangeMarkedCompensatedCount D p i (x (k+1)) a-asepFiniteRangeMarkedCompensatedCount D p i (x k) a)*
        (asepFiniteRangeMarkedCompensatedCount D p j (x (k+1)) a-asepFiniteRangeMarkedCompensatedCount D p j (x k) a) ∂μ)=_
    simp_rw [he]
    rw [Finset.sum_range_sub]
    unfold f x
    rw [asepFiniteRangeMarkedIntervalMeshTimeEnd D s t hst N n hN hn,asepFiniteRangeMarkedIntervalMeshTimeZero]
  · intro k _
    exact (((asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i (x (k+1))).sub (asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i (x k))).integrable_mul
      ((asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp j (x (k+1))).sub (asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp j (x k)))).integrableOn

#print axioms asepFiniteRangeMarkedLocalizedRawCovarianceIncrement
#print axioms asepFiniteRangeMarkedLocalizedRawCovarianceMesh
end
end ASEPTwoPin
