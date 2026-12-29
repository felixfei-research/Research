import ASEPFiniteRangeZeroRateCountPath
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeCarrierPhysicalDisplacementAE (S:Finset Site) (hS:∀z∈S,z≠0)
    (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z):
    let D:=asepFiniteRangeSymmetricCarrier S
    let q:=asepFiniteRangeCarrierRate S p hp hpos
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg,
      ∀t:NNReal,∀k:Fin 2,
      asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate k t a=
      (∑i∈(Finset.univ.filter (fun i:{z:Site // z∈D}=>i.val∈S)),(actualPalmSiteAxis k i.val:ℝ)*
        (asepFiniteRangeMarkedCountRegularization D a t i:ℝ))-(t:ℝ)*(1-ρ)*asepFiniteRangeRateMean S p k:=by
  intro D q
  filter_upwards [asepFiniteRangeCarrierAddedCountZeroAE S hS ρ hρ hρ1 p hp hpos] with a ha
  intro t k
  unfold asepFiniteRangeMarkedCenteredAxisDisplacement asepFiniteRangeMarkedAxisDisplacement
  rw [asepFiniteRangeCarrierMean S p hp hpos k]
  rw [Finset.sum_subset (Finset.filter_subset _ _) (fun i hi hnot=>by
    have h:i.val∉S:=fun hiS=>hnot (Finset.mem_filter.mpr ⟨hi,hiS⟩)
    have H:asepFiniteRangeMarkedCountRegularization D a t i=0:=ha i h t
    simp [H])]

#print axioms asepFiniteRangeCarrierPhysicalDisplacementAE
end
end ASEPTwoPin
