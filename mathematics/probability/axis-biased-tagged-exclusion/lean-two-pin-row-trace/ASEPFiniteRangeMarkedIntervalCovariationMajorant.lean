import ASEPFiniteRangeMarkedIntervalCountQuadraticCovariation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000
def asepFiniteRangeMarkedRawMeshMajorant (D:Finset Site) (p:Site→ℝ) (T:NNReal) (i j:{z:Site // z∈D}) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  ((asepFiniteRangeMarkedCountRegularization D a T i:ℝ)+(T:ℝ)*p i)*
  ((asepFiniteRangeMarkedCountRegularization D a T j:ℝ)+(T:ℝ)*p j)

theorem asepFiniteRangeMarkedRawMeshMajorantIntegrable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
     (T:NNReal) (i j:{z:Site // z∈D}):
    Integrable (asepFiniteRangeMarkedRawMeshMajorant D p T i j) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  have hL (l:{z:Site // z∈D}):MemLp (fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(asepFiniteRangeMarkedCountRegularization D a T l:ℝ)) 2 μ:=
    (memLp_two_iff_integrable_sq (asepFiniteRangeMarkedCountIntegrable D ρ hρ hρ1 p hp l T).aestronglyMeasurable).mpr
      (asepFiniteRangeMarkedCountSquareIntegrable D ρ hρ hρ1 p hp l T)
  exact ((hL i).add (memLp_const ((T:ℝ)*p i))).integrable_mul ((hL j).add (memLp_const ((T:ℝ)*p j)))

theorem asepFiniteRangeMarkedIntervalCompensatedMeshCovariationBound (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (a:(ASEPFiniteRangeMarkedRealTimePath D)) (s T:NNReal) (hst:s≤T) (N n:ℕ) (i j:{z:Site // z∈D}) (hN:T≤N) (hn:0<n)
   
    (ha:∀l:{z:Site // z∈D},∀s:NNReal,asepFiniteRangeMarkedAdaptedCumulativeRate D p l s a=asepFiniteRangeMarkedIntegratedRate D p l 0 s a):
    |asepFiniteRangeMarkedIntervalCompensatedMeshCovariation D p a s T N n i j|≤asepFiniteRangeMarkedRawMeshMajorant D p T i j a:=by
  rw [asepFiniteRangeMarkedIntervalCompensatedMeshCovariationExact D p a s T N n i j ha]
  let x:=fun k=>asepFiniteRangeMarkedIntervalMeshCountInc D a s T n k i
  let y:=fun k=>asepFiniteRangeMarkedIntervalMeshCountInc D a s T n k j
  let u:=fun k=>asepFiniteRangeMarkedIntervalMeshRateInc D p a s T n k i
  let v:=fun k=>asepFiniteRangeMarkedIntervalMeshRateInc D p a s T n k j
  let S:=range (N*n)
  have hx:∀k,0≤x k:=fun k=>asepFiniteRangeMarkedIntervalMeshCountIncNonnegative D a s T n k i
  have hy:∀k,0≤y k:=fun k=>asepFiniteRangeMarkedIntervalMeshCountIncNonnegative D a s T n k j
  have hu:∀k,0≤u k:=fun k=>(asepFiniteRangeMarkedIntervalMeshRateIncBounds D p hp a s T n k hn i).1
  have hv:∀k,0≤v k:=fun k=>(asepFiniteRangeMarkedIntervalMeshRateIncBounds D p hp a s T n k hn j).1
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
      rw [show ∑k∈S,x k=(asepFiniteRangeMarkedCountRegularization D a T i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ) from asepFiniteRangeMarkedIntervalMeshCountSum D a s T hst N n hN hn i,
        show ∑k∈S,y k=(asepFiniteRangeMarkedCountRegularization D a T j:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s j:ℝ) from asepFiniteRangeMarkedIntervalMeshCountSum D a s T hst N n hN hn j,
        show ∑k∈S,u k=asepFiniteRangeMarkedIntegratedRate D p i 0 T a-asepFiniteRangeMarkedIntegratedRate D p i 0 s a from asepFiniteRangeMarkedIntervalMeshRateSum D p a s T hst N n hN hn i,
        show ∑k∈S,v k=asepFiniteRangeMarkedIntegratedRate D p j 0 T a-asepFiniteRangeMarkedIntegratedRate D p j 0 s a from asepFiniteRangeMarkedIntervalMeshRateSum D p a s T hst N n hN hn j]
      unfold asepFiniteRangeMarkedRawMeshMajorant
      have Hi:0≤(asepFiniteRangeMarkedCountRegularization D a T i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ):=sub_nonneg.mpr (by exact_mod_cast asepFiniteRangeMarkedCountRegularizationMono D a hst i)
      have Hj:0≤(asepFiniteRangeMarkedCountRegularization D a T j:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s j:ℝ):=sub_nonneg.mpr (by exact_mod_cast asepFiniteRangeMarkedCountRegularizationMono D a hst j)
      have HRi:=asepFiniteRangeMarkedCumulativeRateIncrementBounds D p hp i a s T hst
      have HRj:=asepFiniteRangeMarkedCumulativeRateIncrementBounds D p hp j a s T hst
      have HLi: (asepFiniteRangeMarkedCountRegularization D a T i:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s i:ℝ)+(asepFiniteRangeMarkedIntegratedRate D p i 0 T a-asepFiniteRangeMarkedIntegratedRate D p i 0 s a)≤(asepFiniteRangeMarkedCountRegularization D a T i:ℝ)+(T:ℝ)*p i:=by
        have hN:0≤(asepFiniteRangeMarkedCountRegularization D a s i:ℝ):=by positivity
        have hR:0≤(s:ℝ)*p i:=mul_nonneg s.2 (hp i)
        linarith only [HRi.2,hN,hR]
      have HLj: (asepFiniteRangeMarkedCountRegularization D a T j:ℝ)-(asepFiniteRangeMarkedCountRegularization D a s j:ℝ)+(asepFiniteRangeMarkedIntegratedRate D p j 0 T a-asepFiniteRangeMarkedIntegratedRate D p j 0 s a)≤(asepFiniteRangeMarkedCountRegularization D a T j:ℝ)+(T:ℝ)*p j:=by
        have hN:0≤(asepFiniteRangeMarkedCountRegularization D a s j:ℝ):=by positivity
        have hR:0≤(s:ℝ)*p j:=mul_nonneg s.2 (hp j)
        linarith only [HRj.2,hN,hR]
      exact mul_le_mul HLi HLj (add_nonneg Hj HRj.1) (add_nonneg (by positivity) (mul_nonneg T.2 (hp i)))

#print axioms asepFiniteRangeMarkedRawMeshMajorantIntegrable
#print axioms asepFiniteRangeMarkedIntervalCompensatedMeshCovariationBound
end
end ASEPTwoPin
