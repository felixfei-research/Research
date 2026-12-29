import ASEPFiniteRangeMarkedTaggedKVFunctionalMomentData
import ASEPFiniteRangeMarkedCorrectedLimitCrossMoment
import ASEPFiniteRangeMarkedTaggedKVFunctionalMomentData
import ASEPFiniteRangeMarkedTaggedKVVectorCrossBracket
import ASEPFiniteRangeCovariancePositiveSpanning
import ASEPFiniteRangeMarkedWeightedDifferenceBracket
import ASEPFiniteRangeMarkedCrossBracketScaling
import ASEPFiniteRangeMarkedCorrectedLimitCrossCovariance
import ASEPFiniteRangeMarkedTaggedKVFunctionalDisplacementComparison
import ASEPActualPalmTaggedProxyAllHorizonTransfer
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 8000000

theorem asepFiniteRangeActualMarkedTaggedKVVectorStrictMomentBracket (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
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
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmLargeJumpSquareSum (fun t=>X t a) T (ε*Real.sqrt T)≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η)∧
      (∀ε η:ℝ,0<ε→0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
        ∃H:(ASEPFiniteRangeMarkedRealTimePath D)→ℝ≥0∞,Measurable H∧
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmLargeJumpSquareSum (fun t=>Y t a) T (ε*Real.sqrt T)≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η)∧
      (∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ) <
        |asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 0 t a-X t a| }) atTop (𝓝 0)∧
        Tendsto (fun T:NNReal=>μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ) <
        |asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 1 t a-Y t a| }) atTop (𝓝 0))∧
      (∀T:NNReal,(∫a,(X T a)^2 ∂μ)=(T:ℝ)*‖U‖^2∧
        (∫a,(Y T a)^2 ∂μ)=(T:ℝ)*‖V‖^2∧(∫a,X T a*Y T a ∂μ)=(T:ℝ)*(inner ℂ U V).re)∧
      (Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 0 T a-X T a)^2 ∂μ)) atTop (𝓝 0)∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p.rate 1 T a-Y T a)^2 ∂μ)) atTop (𝓝 0))∧
      (∀a b:ℝ,a≠0∨b≠0→0<a^2*‖U‖^2+2*a*b*(inner ℂ U V).re+b^2*‖V‖^2):=by
  intro μ
  obtain ⟨V,g,hg,r,rB,u,hRg,hGradU,hML,hM,hBAd,hr,hrB,hXL,hX,hXB,hBp,hBS,hXLin,hXCad,hXE2,hXP⟩:=
    asepFiniteRangeActualMarkedTaggedKVFunctionalMomentData ρ hρ hρ1 D hD hU hSym p R0 hR0 K C hK hC hform hsector hv 0
  obtain ⟨W,h,hh,s,sB,v,hRh,hGradV,hNL,hN,hCAd,hs,hsB,hYL,hY,hYC,hCp,hCS,hYLin,hYCad,hYE2,hYP⟩:=
    asepFiniteRangeActualMarkedTaggedKVFunctionalMomentData ρ hρ hρ1 D hD hU hSym p R0 hR0 K C hK hC hform hsector hv 1
  let M:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p.rate V g r
  let N:=asepFiniteRangeMarkedCompletedEnvMartingale D ρ p.rate W h s
  let X:=fun t a=>asepFiniteRangeMarkedAxisRawMartingale D p.rate 0 t a+M t a
  let Y:=fun t a=>asepFiniteRangeMarkedAxisRawMartingale D p.rate 1 t a+N t a
  let B:=asepFiniteRangeMarkedCompletedCorrectedBracket D ρ p.rate 0 V g rB
  let C:=asepFiniteRangeMarkedCompletedCorrectedBracket D ρ p.rate 1 W h sB
  let A:=asepFiniteRangeRawTagArrowField ρ D p.rate 0+u
  let Z:=asepFiniteRangeRawTagArrowField ρ D p.rate 1+v
  obtain ⟨D0,hDAd,hDMart,hDp,hDS⟩:=asepFiniteRangeMarkedWeightedDifferenceBracket D hD ρ hρ hρ1 p.rate p.nonneg p.positive 0 1 V W g h hg hh hRg hRh
    u v hGradU hGradV M N hML hNL hM.1 hN.1
  let E:=fun t a=>(B t a+C t a-D0 t a)/2
  have hXE:=asepFiniteRangeMarkedCrossBracketPolarization D μ X Y (fun t a=>X t a-Y t a) B C D0 hX hY hBAd hCAd hDAd hXB hYC hDMart
    (fun t=>Eventually.of_forall fun _=>rfl)
  refine ⟨X,Y,B,C,E,u,v,hX,hY,fun t=>⟨hXL t,hYL t⟩,hXB,hYC,hXE,?_,?_,?_,?_,hXLin,hYLin,fun ε hε=>⟨hXP ε hε,hYP ε hε⟩,?_,⟨hXE2,hYE2⟩,?_⟩
  · intro t
    refine ⟨hBAd t,hCAd t,?_⟩
    letI : MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D):=asepFiniteRangeMarkedNaturalPast D t
    exact ((((hBAd t).measurable.add (hCAd t).measurable).sub (hDAd t).measurable).div_const 2).stronglyMeasurable
  · filter_upwards [hXCad,hYCad] with a hx hy
    refine ⟨hx.1,hy.1,fun t ht=>⟨hx.2.1 t ht,hy.2.1 t ht⟩,?_⟩
    intro t ht
    obtain ⟨L,hL⟩:=hx.2.2 t ht
    obtain ⟨Z,hZ⟩:=hy.2.2 t ht
    exact ⟨L,Z,hL,hZ⟩
  · filter_upwards [hBp,hCp,hDp] with a hb hc hd
    refine ⟨hb.1,hc.1,?_,hb.2.1,hc.2.1,?_,hb.2.2,hc.2.2,?_⟩
    · have hb0:B 0 a=0:=hb.1
      have hc0:C 0 a=0:=hc.1
      unfold E;rw [hb0,hc0,hd.1];norm_num
    · unfold E;exact ((hb.2.1.add hc.2.1).sub hd.2.1).div_const _
    · have H(t:NNReal):B t a+C t a-2*E t a=D0 t a:=by unfold E;ring
      simpa only [H] using hd.2.2
  · intro S ε hε
    refine ⟨hBS S ε hε,hCS S ε hε,?_⟩
    have H:=asepFiniteRangeMarkedCrossBracketScaling μ B C D0 (‖A‖^2) (‖Z‖^2) (‖A-Z‖^2) hBS hCS hDS S ε hε
    have he:(‖A‖^2+‖Z‖^2-‖A-Z‖^2)/2=(inner ℂ A Z).re:=by
      rw [norm_sub_sq (𝕜:=ℂ)]
      change (‖A‖^2+‖Z‖^2-(‖A‖^2-2*(inner ℂ A Z).re+‖Z‖^2))/2=_
      ring
    rw [he] at H
    exact H
  · intro T
    obtain ⟨hm,hMLT⟩:=hML T
    obtain ⟨hn,hNLT⟩:=hNL T
    have Hx:=asepFiniteRangeMarkedCorrectedLimitCrossMoment D hD ρ hρ hρ1 p.rate p.nonneg p.positive 0 0 V V g g hg hg hRg hRg u u hGradU hGradU T (M T) (M T) hm hm hMLT hMLT
    have Hy:=asepFiniteRangeMarkedCorrectedLimitCrossMoment D hD ρ hρ hρ1 p.rate p.nonneg p.positive 1 1 W W h h hh hh hRh hRh v v hGradV hGradV T (N T) (N T) hn hn hNLT hNLT
    have Hxy:=asepFiniteRangeMarkedCorrectedLimitCrossMoment D hD ρ hρ hρ1 p.rate p.nonneg p.positive 0 1 V W g h hg hh hRg hRh u v hGradU hGradV T (M T) (N T) hm hn hMLT hNLT
    rw [inner_self_eq_norm_sq_to_K] at Hx Hy
    simp only [←Complex.ofReal_pow,Complex.ofReal_re] at Hx Hy
    exact ⟨by simpa [X,pow_two] using Hx,by simpa [Y,pow_two] using Hy,Hxy⟩
  · intro a b hab
    exact asepFiniteRangeCovariancePositiveSpanning ρ hρ hρ1 D hD p.rate p.nonneg p.positive
      (fun n=>asepFiniteRangeMarkedCylinderGraphVector D ρ p.rate (V n) (g n) (hg n))
      (fun n=>asepFiniteRangeMarkedCylinderGraphVector D ρ p.rate (W n) (h n) (hh n))
      u v hGradU hGradV i j hi hj hd a b hab

#print axioms asepFiniteRangeActualMarkedTaggedKVVectorStrictMomentBracket
end
end ASEPTwoPin
