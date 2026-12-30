import ASEP1DHeightAffineClip
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 1600000
theorem heightMovingTotal_affineClip (S V:Finset ℤ) (N:ℕ) (y c:ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))
    (T t:NNReal) (ht:t≤T) (hf:(labFieldJumpTimes S (labCurrentSupport S V) a t).Finite):
    labMovingFieldTotal S (labCurrentSupport S V) (heightMovingField S V N (heightAffineClip y c T)) a t=
      labMovingFieldTotal S (labCurrentSupport S V) (heightMovingField S V N (fun v=>y+c*v)) a t:=by
  unfold labMovingFieldTotal
  rw [dif_pos hf,dif_pos hf]
  apply Finset.sum_congr rfl
  intro v hv
  have hv':v≤t:=((Set.Finite.mem_toFinset _).mp hv).2.1
  have he:heightMovingField S V N (heightAffineClip y c T) v=heightMovingField S V N (fun v=>y+c*v) v:=by
    unfold heightMovingField
    rw [heightAffineClip_eq y c T v (hv'.trans ht)]
  rw [he]
theorem heightAffinePath_identityAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (N:ℕ) (hN:0<N) (y c:ℝ) (T:NNReal):
    let V:=heightAffineClipBox N y c T
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,t≤T→
      heightBoxPhysicalAverage S V ρ p N (y+c*t) a t-heightBoxPhysicalAverage S V ρ p N y a 0=
      labMovingFieldTotal S (labCurrentSupport S V) (heightMovingField S V N (heightAffineClip y c T)) a t-
      ρ*taggedVelocity S ρ p*t-
      (∫s in 0..(t:ℝ),c*(∑k∈V,heightBoxDerivativeWeight N (y+c*s) k*labCenteredOcc ρ (actualLabOccupation S a s.toNNReal) k)):=by
  dsimp only
  let V:=heightAffineClipBox N y c T
  filter_upwards [labFieldJumpTimes_finiteAE S hS ρ hρ hρ1 p hp,cutCrossingTimes_finiteAE S hS ρ hρ hρ1 p hp,
    actualHeightSpatial_sumAE S hS ρ hρ hρ1 p hp] with a hf hc hs
  intro t ht
  rw [heightMovingTotal_affineClip S V N y c a T t ht (hf _ t)]
  exact heightBoxPath_centeredIdentity S V ρ p N hN y c a (hf _) hc hs t (fun u hu=>by
    have H:=heightAffineClipBox_support N y c T u
    rw [heightAffineClip_eq y c T u (hu.trans ht)] at H
    exact H)
#print axioms heightMovingTotal_affineClip
#print axioms heightAffinePath_identityAE
end
end ASEP1D
