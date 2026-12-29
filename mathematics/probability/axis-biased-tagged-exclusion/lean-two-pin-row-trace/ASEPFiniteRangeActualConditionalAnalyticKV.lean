import ASEPFiniteRangeActualMeanNeutralRateData
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeActualConditionalAnalyticKV (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
    (lam:ℕ→ℝ) (hlam:∀n,0<lam n) (h0:Tendsto lam atTop (𝓝 0)):
    ASEPFiniteRangeActualKVSeqData ρ hρ hρ1 D hD
      (fun z hz=>by obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz;exact neg_ne_zero.mpr (hD w hw)) p lam hlam:=by
  let hD':∀z∈D.image (fun z=>-z),z≠0:=fun z hz=>by obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hz;exact neg_ne_zero.mpr (hD w hw)
  let c:=asepFiniteRangeMatchedRateData D hU p.rate M hM
  let d:=asepFiniteRangeMatchedDifference D hU p.rate M hM
  let r:=asepFiniteRangeCushionRateData D hU d
  let t:=asepFiniteRangeCushionedRateData D hU d (asepFiniteRangeMatchedDifferenceOutsideNonneg D hU p.rate p.nonneg M hM)
  let q:=fun i=>c.rate (asepFiniteRangeDirection i)
  obtain ⟨hq,hqpos,hx,hy⟩:=asepFiniteRangeMatchedRateAxesPositive D hU p.rate M hM
  have hEq: (actualPalmCylinderGraph ρ q).topologicalClosure≤(asepFiniteRangeCylinderGraph ρ D c.rate).topologicalClosure:=
    (asepFiniteRangeMatchedRateGraph ρ D hU p.rate M hM).le
  have hBase:=asepFiniteRangeActualNearestKVSeqData ρ hρ hρ1 D hD hD' c q (fun i=>(hq i).le) hqpos hx hy hEq lam hlam h0
  have hRate:= (asepFiniteRangeActualMeanNeutralRateData D hU hSym p.rate p.nonneg M hM).2.2
  exact asepFiniteRangeActualConvexSubdivision ρ hρ hρ1 D hD hD' c p t r K C hK hC hRate
    (fun f=>(hform f).1) (fun f=>(hform f).2) hsector lam hlam hBase

#print axioms asepFiniteRangeActualConditionalAnalyticKV
end
end ASEPTwoPin
