import ASEPFiniteRangeActualPhysicalFormEquivalence
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeCarrierGenerating (S:Finset Site) (p:Site→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤):
    AddSubgroup.closure ({z:Site|z∈asepFiniteRangeSymmetricCarrier S∧0<(asepFiniteRangeCarrierRate S p hp hpos).rate z}:Set Site)=⊤:=by
  apply top_unique
  rw [←hgen]
  apply AddSubgroup.closure_mono
  intro z hz
  refine ⟨asepFiniteRangeCarrierSubset S hz.1,?_⟩
  rw [asepFiniteRangeCarrierOriginalRate S p hp hpos z hz.1]
  exact hz.2

theorem asepFiniteRangeCarrierMatchedFormClosed (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤)
    (R0:ℝ) (hR0:∀k,|asepFiniteRangeRateMean S p k|/2<R0):
    let D:=asepFiniteRangeSymmetricCarrier S
    let hD:=asepFiniteRangeCarrierNonzero S hS
    let hU:=asepFiniteRangeCarrierUnit S
    let q:=asepFiniteRangeCarrierRate S p hp hpos
    let c:=asepFiniteRangeMatchedRateData D hU q.rate R0 (fun k=>by rw [asepFiniteRangeCarrierMean S p hp hpos];exact hR0 k)
    ∃K:ℝ,1≤K∧∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD q f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f∧
      asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD q f:=by
  intro D hD hU q c
  have hR:∀k,|asepFiniteRangeRateMean D q.rate k|/2<R0:=by
    intro k
    rw [asepFiniteRangeCarrierMean S p hp hpos]
    exact hR0 k
  exact asepFiniteRangeActualMatchedPhysicalFormEquivalence ρ hρ hρ1 D hD hU q R0 hR (asepFiniteRangeCarrierGenerating S p hp hpos hgen)

#print axioms asepFiniteRangeCarrierGenerating
#print axioms asepFiniteRangeCarrierMatchedFormClosed
end
end ASEPTwoPin
