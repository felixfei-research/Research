import ASEPFiniteRangeMarkedPhysicalAllHorizonGridTight
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
theorem asepFiniteRangeGeneratingSupportUnconditionalPhysicalGridTight (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hv:∃i,asepFiniteRangeRateMean S p i≠0)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤):
    let D:=asepFiniteRangeSymmetricCarrier S
    let q:=asepFiniteRangeCarrierRate S p hp hpos
    ∀k:Fin 2,asepAllHorizonGridTight (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg)
      (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate k):=by
  let R0:=1+|asepFiniteRangeRateMean S p 0|+|asepFiniteRangeRateMean S p 1|
  have hR0:∀k,|asepFiniteRangeRateMean S p k|/2<R0:=by
    intro k
    fin_cases k
    · change |asepFiniteRangeRateMean S p 0|/2<R0
      unfold R0
      linarith [abs_nonneg (asepFiniteRangeRateMean S p 0),abs_nonneg (asepFiniteRangeRateMean S p 1)]
    · change |asepFiniteRangeRateMean S p 1|/2<R0
      unfold R0
      linarith [abs_nonneg (asepFiniteRangeRateMean S p 0),abs_nonneg (asepFiniteRangeRateMean S p 1)]
  obtain ⟨C,hC,hsector⟩:=asepFiniteRangeCarrierMatchedSectorClosed ρ hρ hρ1 S hS p hp hpos R0 hR0
  obtain ⟨K,hK,hform⟩:=asepFiniteRangeCarrierMatchedFormClosed ρ hρ hρ1 S hS p hp hpos hgen R0 hR0
  intro D q
  have hR:∀k,|asepFiniteRangeRateMean D q.rate k|/2<R0:=by
    intro k
    rw [asepFiniteRangeCarrierMean S p hp hpos k]
    exact hR0 k
  have hv':∃i,asepFiniteRangeRateMean D q.rate i≠0:=by
    obtain ⟨i,hi⟩:=hv
    exact ⟨i,by rw [asepFiniteRangeCarrierMean S p hp hpos i];exact hi⟩
  intro k
  exact asepFiniteRangeMarkedPhysicalAllHorizonGridTight ρ hρ hρ1 D (asepFiniteRangeCarrierNonzero S hS)
    (asepFiniteRangeCarrierUnit S) (asepFiniteRangeCarrierSymmetric S) q R0 hR K C hK hC hform hsector hv' k
#print axioms asepFiniteRangeGeneratingSupportUnconditionalPhysicalGridTight
end
end ASEPTwoPin
