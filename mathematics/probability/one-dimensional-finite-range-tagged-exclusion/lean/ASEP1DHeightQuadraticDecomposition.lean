import ASEP1DHeightBlockPairMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1800000
def heightMovingPairIntegral (S:Finset ℤ) (ρ:ℝ) (N:ℕ) (y c:ℝ) (T:NNReal) (z:ℤ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  ∫v in 0..(t:ℝ),heightMovingPair ρ N y c T z v.toNNReal (actualLabOccupation S a v.toNNReal)
theorem heightMovingPairIntegral_intervalIntegrable (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (N:ℕ) (hN:0<N) (y c:ℝ) (T t:NNReal) (z:ℤ)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    IntervalIntegrable (fun v=>heightMovingPair ρ N y c T z v.toNNReal (actualLabOccupation S a v.toNNReal)) volume 0 t:=by
  let P:=fun v:ℝ=>((v,actualLabOccupation S a v.toNNReal):ℝ×(ℤ→Bool))
  have hP:Measurable P:=measurable_id.prodMk (heightAffine_occ_measurable S a)
  have h:=(heightMovingPair_measurable ρ N y c T z).comp hP
  change Measurable (fun v:ℝ=>heightMovingPair ρ N y c T z v.toNNReal (actualLabOccupation S a v.toNNReal)) at h
  exact heightBounded_intervalIntegrable _ h 1 (fun v=>heightMovingPair_bound ρ hρ hρ1 N hN y c T v.toNNReal z _) 0 t
theorem heightAffineQuadratic_integral_decompose (S:Finset ℤ) (p:ℤ→ℝ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (N:ℕ) (hN:0<N) (y c:ℝ) (T t:NNReal) (ht:t≤T)
    (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):
    (∫v in 0..(t:ℝ),heightAffineQuadratic S (heightAffineClipBox N y c T) p ρ N y c a v)=
      ∑z∈S,p z*(z:ℝ)*heightMovingPairIntegral S ρ N y c T z a t:=by
  have he:(∫v in 0..(t:ℝ),heightAffineQuadratic S (heightAffineClipBox N y c T) p ρ N y c a v)=
      ∫v in 0..(t:ℝ),∑z∈S,p z*(z:ℝ)*heightMovingPair ρ N y c T z v.toNNReal (actualLabOccupation S a v.toNNReal):=by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (NNReal.coe_nonneg _)] at hv
    have he:(v.toNNReal:ℝ)=v:=Real.coe_toNNReal _ hv.1
    have hvt:v.toNNReal≤T:=NNReal.coe_le_coe.mp (by rw [he];exact hv.2.trans (NNReal.coe_le_coe.mpr ht))
    unfold heightAffineQuadratic labAlignedQuadraticFlux heightMovingPair
    dsimp only
    rw [heightAffineClip_eq y c T _ hvt,he]
  rw [he,intervalIntegral.integral_finset_sum (fun z hz=>(heightMovingPairIntegral_intervalIntegrable S ρ hρ hρ1 N hN y c T t z a).const_mul (p z*(z:ℝ)))]
  unfold heightMovingPairIntegral
  simp_rw [intervalIntegral.integral_const_mul]
#print axioms heightAffineQuadratic_integral_decompose
end
end ASEP1D
