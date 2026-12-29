import ASEPFiniteRangeActualMatchedResidualStrong
import ASEPFiniteRangeReferenceCorrectorEndpointNegligible
import ASEPFiniteRangeReferenceCorrectorGeneratorStrong
import ASEPFiniteRangePhysicalReferenceResidualStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeActualMatchedEndpointNegligible (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (hU:asepFiniteRangeUnitSupport⊆D)
    (hSym:∀z,-z∈D↔z∈D) (p:ASEPFiniteRangePositiveRate D)
    (M:ℝ) (hM:∀k,|asepFiniteRangeRateMean D p.rate k|/2<M) (K C:ℝ) (hK:1≤K) (hC:0≤C)
    (hform:let c:=asepFiniteRangeMatchedRateData D hU p.rate M hM
      ∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f∧
      asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f)
    (hsector:let c:=asepFiniteRangeMatchedRateData D hU p.rate M hM
      let d:=asepFiniteRangeMatchedDifference D hU p.rate M hM
      let r:=asepFiniteRangeCushionRateData D hU d
      let t:=asepFiniteRangeCushionedRateData D hU d (asepFiniteRangeMatchedDifferenceOutsideNonneg D hU p.rate p.nonneg M hM)
      ∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD t-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u) v.1‖≤
        C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c v‖)
    (hv:∃i,asepFiniteRangeRateMean D p.rate i≠0) (k:Fin 2)
    (ε:ℝ) (hε:0<ε):
    let c:=asepFiniteRangeMatchedRateData D hU p.rate M hM
    let q:=fun i=>c.rate (asepFiniteRangeDirection i)
    let a:=fun n=>asepFiniteRangeReferenceCorrectorActualPair D hD ρ hρ hρ1 p.rate p.nonneg p.positive q k n
    Tendsto (fun n:ℕ=>(asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg)
      {ω|∃t:NNReal,t≤(((n+1)^10:ℕ):NNReal)∧ε*actualPalmCorrectorGridScale n<
        |asepFiniteRangeCloudGraphEndpoint D hD ρ hρ hρ1 p.rate p.nonneg p.positive (a n).1 (a n).2 t ω| }) atTop (𝓝 0):=by
  intro c q a
  obtain ⟨u,v,hu,hvL,_,_⟩:=asepFiniteRangeActualMatchedResidualStrong ρ hρ hρ1 D hD hU hSym p M hM K C hK hC hform hsector hv k
  have hvq:∃i,actualPalmTaggedVelocity q i≠0:=by
    obtain ⟨i,hi⟩:=hv
    refine ⟨i,?_⟩
    rw [asepFiniteRangeNearestVelocityExact]
    exact hi ∘ (by
      intro h
      simpa [c,asepFiniteRangeMatchedRateData,asepMatchedNearestRateMean] using h)
  let Q:=fun n=>(a n).1
  let hQ:=fun n=>(a n).2
  have hU':Tendsto (fun n=>asepFiniteRangeArrowGradientGraph ρ hρ hρ1 D hD p.rate p.nonneg p.positive (Q n) (hQ n)) atTop (𝓝 u.1):=
    (continuous_subtype_val.tendsto u).comp hu
  have hL:=asepFiniteRangeReferenceCorrectorGeneratorStrong D hD ρ hρ hρ1 p.rate p.nonneg p.positive q k hvq v hvL
  exact asepFiniteRangeReferenceCorrectorEndpointNegligible D hD ρ hρ hρ1 p.rate p.nonneg p.positive q k hvq Q hQ
    (asepFiniteRangeReferenceCorrectorActualFirst D hD ρ hρ hρ1 p.rate p.nonneg p.positive q k) u.1
    (v-asepFiniteRangeDriftCloud ρ D p.rate k) hU' hL ε hε

#print axioms asepFiniteRangeActualMatchedEndpointNegligible
end
end ASEPTwoPin
