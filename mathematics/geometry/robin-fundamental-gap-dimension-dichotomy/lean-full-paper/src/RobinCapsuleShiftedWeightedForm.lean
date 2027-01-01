import RobinCapsuleWeightedTransform
import RobinSmoothDriftUncut
import RobinCapsuleFieldBoundary
noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology NNReal ENNReal ContDiff
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2200000
theorem cap_radial_sq_domain (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) {x:Ambient d} (hx:x∈actualCapsule d D ε):
    capRadialSq (capTransverseIndices d) ε x∈Icc (0:ℝ) 1 := by
  have H:=(capsule_mem_squared d hε hD.le x).1 hx
  rw [cap_radial_sq_readout]
  exact ⟨by positivity,(div_le_iff₀ (sq_pos_of_pos hε)).2 (by nlinarith [sq_nonneg (capsuleAxialExcess D ε (capsuleAxial d x))])⟩
theorem cap_weighted_form (d:ℕ) {D ε β:ℝ} (hε:0<ε) (hD:ε<D/2)
    {f:Ambient d→ℝ} (hf:ContDiff ℝ 1 f):
    let K:=capsuleActualCentered d D ε hε hD
    let S:=capTransverseIndices d
    let W:=capWeight S ε (ε*β)
    let g:=fun z=>W z*f z
    let hg:ContDiff ℝ 1 g:=((cap_weight_smooth S ε (ε*β)).of_le (by simp)).mul hf
    robinActualQ K β (H1SmoothValue K.region g hg)=
      (∫ z,W z^2*gradientSq f z ∂BulkMeasure K.region.carrier)+
      (∫ z,capResidual S ε (ε*β) z*W z^2*f z^2 ∂BulkMeasure K.region.carrier)+
      (∫ z,β*(capsuleNormal d D ε z 0)^2*(1+ε*β*capRadialSq S ε z/(d+3))*W z^2*f z^2 ∂surfaceMeasure K) := by
  dsimp only
  let K:=capsuleActualCentered d D ε hε hD
  let S:=capTransverseIndices d
  let W:=capWeight S ε (ε*β)
  let g:=fun z=>W z*f z
  let hg:ContDiff ℝ 1 g:=((cap_weight_smooth S ε (ε*β)).of_le (by simp)).mul hf
  change robinActualQ K β (H1SmoothValue K.region g hg)=_
  rw [smooth_drift_uncut K (by omega) β hg (capDrift S ε (ε*β)) (fun i=>(cap_drift_smooth S ε (ε*β) i).of_le (by simp))]
  congr 1
  · congr 1
    · apply integral_congr_ae
      exact ae_of_all _ fun x=>by
        change (∑ i:Fin (d+2),(bulkPartial i g x-capDrift S ε (ε*β) i x*g x)^2)=W x^2*gradientSq f x
        have H (i:Fin (d+2)):bulkPartial i g x-capDrift S ε (ε*β) i x*g x=W x*bulkPartial i f x:=cap_weighted_partial S hε.ne' (ε*β) hf x i
        simp_rw [H,mul_pow]
        unfold gradientSq
        rw [Finset.mul_sum]
    · apply integral_congr_ae
      exact ae_of_all _ fun z=>by unfold capResidual g;ring
  · apply integral_congr_ae
    filter_upwards [cap_boundary_coefficient_ae d (β:=β) hε hD] with z hz
    change (β+∑ i:Fin (d+2),outwardCovector K.region K.center z (EuclideanSpace.single i 1)*capDrift S ε (ε*β) i z)*g z^2=_
    change (β+∑ i:Fin (d+2),outwardCovector (capsuleActualRegion d D ε hε hD) 0 z (EuclideanSpace.single i 1)*capDrift (capTransverseIndices d) ε (ε*β) i z)*g z^2=_
    rw [hz]
    unfold g W S;ring
#print axioms cap_radial_sq_domain
#print axioms cap_weighted_form
end RobinFull
