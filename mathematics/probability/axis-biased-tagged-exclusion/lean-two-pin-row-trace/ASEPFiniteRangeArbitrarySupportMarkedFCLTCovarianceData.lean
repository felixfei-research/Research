import ASEPFiniteRangeCarrierPhysicalDisplacement
import ASEPFiniteRangeMarkedTaggedKVVectorStrictMomentBracket
import ASEPFiniteRangeMarkedPhysicalCenteredMean
import ASEPFiniteRangeMarkedTaggedKVVectorStrictFiniteVariationCrossBracket
import ASEPFiniteRangeMarkedVectorMaxJumpMajorant
import ASEPFiniteRangeMarkedTaggedKVVectorStrictCadlagCrossBracket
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

theorem asepFiniteRangeArbitrarySupportMarkedFCLTCovarianceData (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (R0:ℝ) (hR0:∀k,|asepFiniteRangeRateMean S p k|/2<R0) (K C:ℝ) (hK:1≤K) (hC:0≤C)
    (hform:let D:=asepFiniteRangeSymmetricCarrier S
      let hD:=asepFiniteRangeCarrierNonzero S hS
      let hU:=asepFiniteRangeCarrierUnit S
      let q:=asepFiniteRangeCarrierRate S p hp hpos
      let c:=asepFiniteRangeMatchedRateData D hU q.rate R0 (fun k=>by rw [asepFiniteRangeCarrierMean S p hp hpos];exact hR0 k)
      ∀f,asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD q f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f∧
      asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD c f≤K^2*asepFiniteRangeRateCoreEnergy ρ hρ hρ1 D hD q f)
    (hsector:let D:=asepFiniteRangeSymmetricCarrier S
      let hD:=asepFiniteRangeCarrierNonzero S hS
      let hU:=asepFiniteRangeCarrierUnit S
      let q:=asepFiniteRangeCarrierRate S p hp hpos
      let c:=asepFiniteRangeMatchedRateData D hU q.rate R0 (fun k=>by rw [asepFiniteRangeCarrierMean S p hp hpos];exact hR0 k)
      let d:=asepFiniteRangeMatchedDifference D hU q.rate R0 (fun k=>by rw [asepFiniteRangeCarrierMean S p hp hpos];exact hR0 k)
      let r:=asepFiniteRangeCushionRateData D hU d
      let t:=asepFiniteRangeCushionedRateData D hU d (asepFiniteRangeMatchedDifferenceOutsideNonneg D hU q.rate q.nonneg R0 (fun k=>by rw [asepFiniteRangeCarrierMean S p hp hpos];exact hR0 k))
      ∀u v:asepFiniteRangeCommonCylinderCore,
      ‖inner ℂ ((asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD t-asepFiniteRangeRateCoreGenerator ρ hρ hρ1 D hD r) u) v.1‖≤
        C*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c u‖*‖asepFiniteRangeRateCoreGradient ρ hρ hρ1 D hD c v‖)
    (hv:∃i,asepFiniteRangeRateMean S p i≠0)
    (i j:{z:Site // z∈S}) (hi:0<p i.val) (hj:0<p j.val)
    (hd:i.val.1*j.val.2-i.val.2*j.val.1≠0):
    let D:=asepFiniteRangeSymmetricCarrier S
    let q:=asepFiniteRangeCarrierRate S p hp hpos
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 q.rate q.nonneg
    ∃(X Y B C E:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ) (u v:(ASEPFiniteRangeArrowL2 D)),
      let U:=asepFiniteRangeRawTagArrowField ρ D q.rate 0+u
      let V:=asepFiniteRangeRawTagArrowField ρ D q.rate 1+v
      asepFiniteRangeMarkedNaturalMartingaleProperty D μ X∧asepFiniteRangeMarkedNaturalMartingaleProperty D μ Y∧
      (∀t,MemLp (X t) 2 μ∧MemLp (Y t) 2 μ)∧
      asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>(X t a)^2-B t a)∧
      asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>(Y t a)^2-C t a)∧
      asepFiniteRangeMarkedNaturalMartingaleProperty D μ (fun t a=>X t a*Y t a-E t a)∧
      (∀t,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (B t)∧
        @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (C t)∧
        @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast D t) (E t))∧
      (∀ᵐa∂μ,X 0 a=0∧Y 0 a=0∧
        (∀t:ℝ,0≤t→Tendsto (fun v:ℝ=>X v.toNNReal a) (𝓝[≥] t) (𝓝 (X t.toNNReal a))∧
          Tendsto (fun v:ℝ=>Y v.toNNReal a) (𝓝[≥] t) (𝓝 (Y t.toNNReal a)))∧
        (∀t:ℝ,0<t→∃L Z:ℝ,Tendsto (fun v:ℝ=>X v.toNNReal a) (𝓝[<] t) (𝓝 L)∧
          Tendsto (fun v:ℝ=>Y v.toNNReal a) (𝓝[<] t) (𝓝 Z)))∧
      (∀ᵐa∂μ,B 0 a=0∧C 0 a=0∧E 0 a=0∧Continuous (fun t=>B t a)∧Continuous (fun t=>C t a)∧Continuous (fun t=>E t a)∧Monotone (fun t=>B t a)∧Monotone (fun t=>C t a)∧Monotone (fun t=>B t a+C t a-2*E t a))∧
      (∀S:NNReal,∀ε:ℝ,0<ε→
        Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*B (T*(s:ℝ)).toNNReal a-‖U‖^2*(s:ℝ)| }) atTop (𝓝 0)∧
        Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*C (T*(s:ℝ)).toNNReal a-‖V‖^2*(s:ℝ)| }) atTop (𝓝 0)∧
        Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*E (T*(s:ℝ)).toNNReal a-(inner ℂ U V).re*(s:ℝ)| }) atTop (𝓝 0))∧
      (∀ε η:ℝ,0<ε→0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
        ∃H:(ASEPFiniteRangeMarkedRealTimePath D)→ℝ≥0∞,Measurable H∧
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmVectorLargeJumpSquareSum (fun t=>X t a) (fun t=>Y t a) T (ε*Real.sqrt T)≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η)∧
      (∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ) <
        max |asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate 0 t a-X t a|
            |asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate 1 t a-Y t a| }) atTop (𝓝 0))∧
      (∀η:ℝ,0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
        ∃H:(ASEPFiniteRangeMarkedRealTimePath D)→ℝ≥0∞,Measurable H∧
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmVectorMaxJumpSquare (fun t=>X t a) (fun t=>Y t a) T≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η)∧
      (∀k:Fin 2,∀T:NNReal,(∫a,asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate k T a ∂μ)=0)∧
      (Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate 0 T a)^2 ∂μ)) atTop (𝓝 (‖U‖^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate 1 T a)^2 ∂μ)) atTop (𝓝 (‖V‖^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate 0 T a*asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate 1 T a ∂μ)) atTop (𝓝 (inner ℂ U V).re))∧
      (∀a b:ℝ,a≠0∨b≠0→0<a^2*‖U‖^2+2*a*b*(inner ℂ U V).re+b^2*‖V‖^2)∧
      (∀(F:(NNReal→ℝ×ℝ)→ℝ) (K:ℝ),0≤K→(∀f,|F f|≤K)→
        (∀f g:NNReal→ℝ×ℝ,∀ε:ℝ,0<ε→(∀s≤1,max |(f s).1-(g s).1| |(f s).2-(g s).2|≤ε)→|F f-F g|≤ε)→
        (∀T,Measurable (fun a=>F (actualPalmScaledVectorPath (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate 0)
          (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate 1) T a)))→
        (∀T,Measurable (fun a=>F (actualPalmScaledVectorPath X Y T a)))→
        Tendsto (fun T:NNReal=>(∫a,F (actualPalmScaledVectorPath (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate 0)
          (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ q.rate 1) T a) ∂μ)-
          (∫a,F (actualPalmScaledVectorPath X Y T a) ∂μ)) atTop (𝓝 0)) :=by
  intro D q
  have hR:∀k,|asepFiniteRangeRateMean D q.rate k|/2<R0:=by
    intro k
    rw [asepFiniteRangeCarrierMean S p hp hpos k]
    exact hR0 k
  have hv':∃i,asepFiniteRangeRateMean D q.rate i≠0:=by
    obtain ⟨i,hi⟩:=hv
    exact ⟨i,by rw [asepFiniteRangeCarrierMean S p hp hpos i];exact hi⟩
  let I:{z:Site // z∈D}:=⟨i.val,asepFiniteRangeCarrierSubset S i.property⟩
  let J:{z:Site // z∈D}:=⟨j.val,asepFiniteRangeCarrierSubset S j.property⟩
  have hI:0<q.rate I.val:=by
    rw [asepFiniteRangeCarrierOriginalRate S p hp hpos i.val i.property]
    exact hi
  have hJ:0<q.rate J.val:=by
    rw [asepFiniteRangeCarrierOriginalRate S p hp hpos j.val j.property]
    exact hj
  exact asepFiniteRangeActualMarkedTaggedKVVectorNondegenerateFCLTCovarianceData ρ hρ hρ1 D
    (asepFiniteRangeCarrierNonzero S hS) (asepFiniteRangeCarrierUnit S) (asepFiniteRangeCarrierSymmetric S)
    q R0 hR K C hK hC hform hsector hv' I J hI hJ hd

#print axioms asepFiniteRangeArbitrarySupportMarkedFCLTCovarianceData
end
end ASEPTwoPin
