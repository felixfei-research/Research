import ASEPFiniteRangeMarkedTaggedKVVectorCrossBracket
import ASEPFiniteRangeMarkedVectorLindeberg
import ASEPFiniteRangeMarkedWeightedDifferenceBracket
import ASEPFiniteRangeMarkedCrossBracketScaling
import ASEPFiniteRangeMarkedCorrectedLimitCrossCovariance
import ASEPFiniteRangeMarkedTaggedKVFunctionalDisplacementComparison
import ASEPActualPalmTaggedProxyAllHorizonTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 8000000

theorem asepFiniteRangeActualMarkedTaggedKVVectorFunctionalComparison (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (hU:asepFiniteRangeUnitSupport⊆D)
    (hSym:∀z,-z∈D↔z∈D) (p:ASEPFiniteRangePositiveRate D)
    (R0:ℝ) (hR0:∀k,|asepFiniteRangeRateMean D p.rate k|/2<R0) (K C:ℝ) (hK:1≤K) (hC:0≤C)
    (hform:let c:=asepFiniteRangeMatchedRateData D hU p.rate R0 hR0
      ∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f∧
      asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD p f)
    (hsector:let c:=asepFiniteRangeMatchedRateData D hU p.rate R0 hR0
      let d:=asepFiniteRangeMatchedDifference D hU p.rate R0 hR0
      let r:=asepFiniteRangeCushionRateData D hU d
      let t:=asepFiniteRangeCushionedRateData D hU d (asepFiniteRangeMatchedDifferenceOutsideNonneg D hU p.rate p.nonneg R0 hR0)
      ∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD t-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u) v.1‖≤
        C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c v‖)
    (hv:∃i,asepFiniteRangeRateMean D p.rate i≠0):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg
    ∃(X Y B C E:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ) (u v:(ASEPFiniteRangeArrowL2 D)),
      let U:=asepFiniteRangeRawTagArrowField ρ D p.rate 0+u
      let V:=asepFiniteRangeRawTagArrowField ρ D p.rate 1+v
      asepFiniteRangeMarkedNaturalMartingaleProperty D μ X∧asepFiniteRangeMarkedNaturalMartingaleProperty D μ Y∧
      (∀t,MemLp (X t) 2 μ∧MemLp (Y t) 2 μ)∧
      asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>(X t a)^2-B t a)∧
      asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>(Y t a)^2-C t a)∧
      asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>X t a*Y t a-E t a)∧
      (∀ᵐa∂μ,B 0 a=0∧C 0 a=0∧E 0 a=0∧Continuous (fun t=>B t a)∧Continuous (fun t=>C t a)∧Continuous (fun t=>E t a))∧
      (∀S:NNReal,∀ε:ℝ,0<ε→
        Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*B (T*(s:ℝ)).toNNReal a-‖U‖^2*(s:ℝ)| }) atTop (𝓝 0)∧
        Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*C (T*(s:ℝ)).toNNReal a-‖V‖^2*(s:ℝ)| }) atTop (𝓝 0)∧
        Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*E (T*(s:ℝ)).toNNReal a-(inner ℂ U V).re*(s:ℝ)| }) atTop (𝓝 0))∧
      (∀ε η:ℝ,0<ε→0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
        ∃H:(ASEPFiniteRangeMarkedRealTimePath D)→ℝ≥0∞,Measurable H∧
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmVectorLargeJumpSquareSum (fun t=>X t a) (fun t=>Y t a) T (ε*Real.sqrt T)≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η)∧
      (∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ) <
        max |asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 0 t a-X t a|
            |asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 1 t a-Y t a| }) atTop (𝓝 0))∧
      (∀a b:ℝ,0≤a^2*‖U‖^2+2*a*b*(inner ℂ U V).re+b^2*‖V‖^2) :=by
  intro μ
  obtain ⟨X,Y,B,C,E,u,v,hX,hY,hXY,hXB,hYC,hXE,hBC,hBS,hXL,hYL,hR,hPSD⟩:=
    asepFiniteRangeActualMarkedTaggedKVVectorCrossBracket ρ hρ hρ1 D hD hU hSym p R0 hR0 K C hK hC hform hsector hv
  refine ⟨X,Y,B,C,E,u,v,hX,hY,hXY,hXB,hYC,hXE,hBC,hBS,
    asepFiniteRangeMarkedVectorLindeberg μ X Y hXL hYL,?_,hPSD⟩
  intro ε hε
  have H:=hR ε hε
  have Hsum:=H.1.add H.2
  simp only [zero_add] at Hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds Hsum (fun _=>zero_le _) ?_
  intro T
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro a ha
  obtain ⟨t,ht,h⟩:=ha
  rcases (lt_max_iff.mp h) with hx|hy
  · exact Or.inl ⟨t,ht,hx⟩
  · exact Or.inr ⟨t,ht,hy⟩

#print axioms asepFiniteRangeActualMarkedTaggedKVVectorFunctionalComparison
end
end ASEPTwoPin
