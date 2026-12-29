import ASEPFiniteRangeActualConditionalKVOneSided
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeActualConditionalAnalyticKVOneSided (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
    :let hD':∀z∈D.image (fun z=>-z),z≠0:=fun z hz=>by obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz;exact neg_ne_zero.mpr (hD w hw)
    let E:=asepFiniteRangeRateEnergy ρ hρ hρ1 D hD p
    ∃A₀:E→L[ℂ] (GlobalCloudL2×E),‖A₀‖≤2∧(∀b,(A₀ b).1=0)∧
      ∀b,Tendsto (fun lam=>asepFiniteRangeRateDualResolventAllMass ρ hρ hρ1 D hD hD' p lam b) (nhdsWithin 0 (Ioi 0)) (𝓝 (A₀ b)):=by
  intro hD' E
  exact asepFiniteRangeActualKVAllSequenceOperator ρ hρ hρ1 D hD hD' p
    (asepFiniteRangeActualConditionalAnalyticKV ρ hρ hρ1 D hD hU hSym p M hM K C hK hC hform hsector)

#print axioms asepFiniteRangeActualConditionalAnalyticKVOneSided
end
end ASEPTwoPin
