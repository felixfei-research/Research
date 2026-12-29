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

theorem asepFiniteRangeActualMarkedTaggedKVVectorNondegenerateFCLTCovarianceData (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
    (hv:∃i,asepFiniteRangeRateMean D p.rate i≠0)
    (i j:{z:Site // z∈D}) (hi:0<p.rate i.val) (hj:0<p.rate j.val)
    (hd:i.val.1*j.val.2-i.val.2*j.val.1≠0):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p.rate p.nonneg
    ∃(X Y B C E:NNReal→(ASEPFiniteRangeMarkedRealTimePath D)→ℝ) (u v:(ASEPFiniteRangeArrowL2 D)),
      let U:=asepFiniteRangeRawTagArrowField ρ D p.rate 0+u
      let V:=asepFiniteRangeRawTagArrowField ρ D p.rate 1+v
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
        max |asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 0 t a-X t a|
            |asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 1 t a-Y t a| }) atTop (𝓝 0))∧
      (∀η:ℝ,0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
        ∃H:(ASEPFiniteRangeMarkedRealTimePath D)→ℝ≥0∞,Measurable H∧
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmVectorMaxJumpSquare (fun t=>X t a) (fun t=>Y t a) T≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η)∧
      (∀k:Fin 2,∀T:NNReal,(∫a,asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate k T a ∂μ)=0)∧
      (Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 0 T a)^2 ∂μ)) atTop (𝓝 (‖U‖^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 1 T a)^2 ∂μ)) atTop (𝓝 (‖V‖^2))∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 0 T a*asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 1 T a ∂μ)) atTop (𝓝 (inner ℂ U V).re))∧
      (∀a b:ℝ,a≠0∨b≠0→0<a^2*‖U‖^2+2*a*b*(inner ℂ U V).re+b^2*‖V‖^2)∧
      (∀(F:(NNReal→ℝ×ℝ)→ℝ) (K:ℝ),0≤K→(∀f,|F f|≤K)→
        (∀f g:NNReal→ℝ×ℝ,∀ε:ℝ,0<ε→(∀s≤1,max |(f s).1-(g s).1| |(f s).2-(g s).2|≤ε)→|F f-F g|≤ε)→
        (∀T,Measurable (fun a=>F (actualPalmScaledVectorPath (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 0)
          (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 1) T a)))→
        (∀T,Measurable (fun a=>F (actualPalmScaledVectorPath X Y T a)))→
        Tendsto (fun T:NNReal=>(∫a,F (actualPalmScaledVectorPath (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 0)
          (asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 1) T a) ∂μ)-
          (∫a,F (actualPalmScaledVectorPath X Y T a) ∂μ)) atTop (𝓝 0)) :=by
  intro μ
  obtain ⟨X,Y,B,C,E,u,v,hX,hY,hXY,hXB,hYC,hXE,hAd,hCad,hBC,hBS,hXL,hYL,hR,hMom,hErr,hPSD⟩:=
    asepFiniteRangeActualMarkedTaggedKVVectorStrictMomentBracket ρ hρ hρ1 D hD hU hSym p R0 hR0 K C hK hC hform hsector hv i j hi hj hd
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p.rate p.nonneg
  have hLin:=asepFiniteRangeMarkedVectorLindeberg μ X Y hXL hYL
  have hRem:∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ) <
        max |asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 0 t a-X t a|
            |asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 1 t a-Y t a| }) atTop (𝓝 0):=by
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
  refine ⟨X,Y,B,C,E,u,v,hX,hY,hXY,hXB,hYC,hXE,hAd,hCad,hBC,hBS,hLin,hRem,
    asepFiniteRangeMarkedVectorMaxJumpMajorant μ X Y hLin,asepFiniteRangeMarkedCenteredDisplacementMeanZero D hD ρ hρ hρ1 p.rate p.nonneg,?_,hPSD,
    actualPalmScaledVectorBoundedTestTransfer μ X Y _ _ hRem⟩
  let P:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 0
  let Q:=asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 1
  let U:=asepFiniteRangeRawTagArrowField ρ D p.rate 0+u
  let V:=asepFiniteRangeRawTagArrowField ρ D p.rate 1+v
  have hP:=asepFiniteRangeMarkedCenteredDisplacementL2 D hD ρ hρ hρ1 p.rate p.nonneg 0
  have hQ:=asepFiniteRangeMarkedCenteredDisplacementL2 D hD ρ hρ hρ1 p.rate p.nonneg 1
  have hPX:=actualPalmRealL2CovarianceTransfer μ P P X X hP hP (fun T=>(hXY T).1) (fun T=>(hXY T).1)
    (‖U‖^2) (‖U‖^2) (‖U‖^2) (sq_nonneg _) (sq_nonneg _) (fun T=>(hMom T).1) (fun T=>(hMom T).1)
    (fun T=>by simpa [pow_two] using (hMom T).1) hErr.1 hErr.1
  have hQY:=actualPalmRealL2CovarianceTransfer μ Q Q Y Y hQ hQ (fun T=>(hXY T).2) (fun T=>(hXY T).2)
    (‖V‖^2) (‖V‖^2) (‖V‖^2) (sq_nonneg _) (sq_nonneg _) (fun T=>(hMom T).2.1) (fun T=>(hMom T).2.1)
    (fun T=>by simpa [pow_two] using (hMom T).2.1) hErr.2 hErr.2
  have hPQ:=actualPalmRealL2CovarianceTransfer μ P Q X Y hP hQ (fun T=>(hXY T).1) (fun T=>(hXY T).2)
    (‖U‖^2) (‖V‖^2) (inner ℂ U V).re (sq_nonneg _) (sq_nonneg _) (fun T=>(hMom T).1) (fun T=>(hMom T).2.1)
    (fun T=>(hMom T).2.2) hErr.1 hErr.2
  exact ⟨by simpa [pow_two] using hPX,by simpa [pow_two] using hQY,hPQ⟩

#print axioms asepFiniteRangeActualMarkedTaggedKVVectorNondegenerateFCLTCovarianceData
end
end ASEPTwoPin
