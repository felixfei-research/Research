import ASEPActualPalmMarkedTaggedKVFunctionalMomentData
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedTaggedKVVectorMomentBracket (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (hx:0<p 0+p 1) (hy:0<p 2+p 3)
    (hv:∃i,actualPalmTaggedVelocity p i≠0):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    ∃(X Y B C E:NNReal→ActualPalmMarkedRealTimePath→ℝ) (u v:ActualPalmArrowL2),
      let U:=actualPalmRawTagArrowField ρ p 0+u
      let V:=actualPalmRawTagArrowField ρ p 1+v
      actualPalmMarkedNaturalMartingaleProperty μ X∧actualPalmMarkedNaturalMartingaleProperty μ Y∧
      (∀t,MemLp (X t) 2 μ∧MemLp (Y t) 2 μ)∧
      actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>(X t a)^2-B t a)∧
      actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>(Y t a)^2-C t a)∧
      actualPalmMarkedNaturalMartingaleProperty μ (fun t a=>X t a*Y t a-E t a)∧
      (∀t,@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (B t)∧
        @StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (C t)∧
        @StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast t) (E t))∧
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
        ∃H:ActualPalmMarkedRealTimePath→ℝ≥0∞,Measurable H∧
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmLargeJumpSquareSum (fun t=>X t a) T (ε*Real.sqrt T)≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η)∧
      (∀ε η:ℝ,0<ε→0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
        ∃H:ActualPalmMarkedRealTimePath→ℝ≥0∞,Measurable H∧
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmLargeJumpSquareSum (fun t=>Y t a) T (ε*Real.sqrt T)≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η)∧
      (∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ) <
        |actualPalmMarkedCenteredAxisDisplacement ρ p 0 t a-X t a|}) atTop (𝓝 0)∧
        Tendsto (fun T:NNReal=>μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ) <
        |actualPalmMarkedCenteredAxisDisplacement ρ p 1 t a-Y t a|}) atTop (𝓝 0))∧
      (∀T:NNReal,(∫a,(X T a)^2 ∂μ)=(T:ℝ)*‖U‖^2∧
        (∫a,(Y T a)^2 ∂μ)=(T:ℝ)*‖V‖^2∧(∫a,X T a*Y T a ∂μ)=(T:ℝ)*(inner ℂ U V).re)∧
      (Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(actualPalmMarkedCenteredAxisDisplacement ρ p 0 T a-X T a)^2 ∂μ)) atTop (𝓝 0)∧
       Tendsto (fun T:NNReal=>(T:ℝ)⁻¹*(∫a,(actualPalmMarkedCenteredAxisDisplacement ρ p 1 T a-Y T a)^2 ∂μ)) atTop (𝓝 0))∧
      (∀a b:ℝ,a≠0∨b≠0→0<a^2*‖U‖^2+2*a*b*(inner ℂ U V).re+b^2*‖V‖^2):=by
  intro μ
  obtain ⟨V,g,hg,r,rB,u,hRg,hU,hML,hM,hBAd,hr,hrB,hXL,hX,hXB,hBp,hBS,hXLin,hXCad,hXE2,hXP⟩:=
    actualPalmMarkedTaggedKVFunctionalMomentData ρ hρ hρ1 p hp hpos hx hy 0 hv
  obtain ⟨W,h,hh,s,sB,v,hRh,hV,hNL,hN,hCAd,hs,hsB,hYL,hY,hYC,hCp,hCS,hYLin,hYCad,hYE2,hYP⟩:=
    actualPalmMarkedTaggedKVFunctionalMomentData ρ hρ hρ1 p hp hpos hx hy 1 hv
  let M:=actualPalmMarkedCompletedEnvMartingale ρ p V g r
  let N:=actualPalmMarkedCompletedEnvMartingale ρ p W h s
  let X:=fun t a=>actualPalmMarkedAxisRawMartingale p 0 t a+M t a
  let Y:=fun t a=>actualPalmMarkedAxisRawMartingale p 1 t a+N t a
  let B:=actualPalmMarkedCompletedCorrectedBracket ρ p 0 V g rB
  let C:=actualPalmMarkedCompletedCorrectedBracket ρ p 1 W h sB
  let A:=actualPalmRawTagArrowField ρ p 0+u
  let Z:=actualPalmRawTagArrowField ρ p 1+v
  obtain ⟨D,hDAd,hD,hDp,hDS⟩:=actualPalmMarkedWeightedDifferenceBracket ρ hρ hρ1 p hp hpos 0 1 V W g h hg hh hRg hRh
    u v hU hV M N hML hNL hM.1 hN.1
  let E:=fun t a=>(B t a+C t a-D t a)/2
  have hXE:=actualPalmMarkedCrossBracketPolarization μ X Y (fun t a=>X t a-Y t a) B C D hX hY hBAd hCAd hDAd hXB hYC hD
    (fun t=>Eventually.of_forall fun _=>rfl)
  refine ⟨X,Y,B,C,E,u,v,hX,hY,fun t=>⟨hXL t,hYL t⟩,hXB,hYC,hXE,?_,?_,?_,?_,hXLin,hYLin,fun ε hε=>⟨hXP ε hε,hYP ε hε⟩,?_,⟨hXE2,hYE2⟩,?_⟩
  · intro t
    refine ⟨hBAd t,hCAd t,?_⟩
    letI : MeasurableSpace ActualPalmMarkedRealTimePath:=actualPalmMarkedNaturalPast t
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
    · have H(t:NNReal):B t a+C t a-2*E t a=D t a:=by unfold E;ring
      simpa only [H] using hd.2.2
  · intro S ε hε
    refine ⟨hBS S ε hε,hCS S ε hε,?_⟩
    have H:=actualPalmMarkedCrossBracketScaling μ B C D (‖A‖^2) (‖Z‖^2) (‖A-Z‖^2) hBS hCS hDS S ε hε
    have he:(‖A‖^2+‖Z‖^2-‖A-Z‖^2)/2=(inner ℂ A Z).re:=by
      rw [norm_sub_sq (𝕜:=ℂ)]
      change (‖A‖^2+‖Z‖^2-(‖A‖^2-2*(inner ℂ A Z).re+‖Z‖^2))/2=_
      ring
    rw [he] at H
    exact H
  · intro T
    obtain ⟨hm,hMLT⟩:=hML T
    obtain ⟨hn,hNLT⟩:=hNL T
    have Hx:=actualPalmMarkedCorrectedLimitCrossMoment ρ hρ hρ1 p hp hpos 0 0 V V g g hg hg hRg hRg u u hU hU T (M T) (M T) hm hm hMLT hMLT
    have Hy:=actualPalmMarkedCorrectedLimitCrossMoment ρ hρ hρ1 p hp hpos 1 1 W W h h hh hh hRh hRh v v hV hV T (N T) (N T) hn hn hNLT hNLT
    have Hxy:=actualPalmMarkedCorrectedLimitCrossMoment ρ hρ hρ1 p hp hpos 0 1 V W g h hg hh hRg hRh u v hU hV T (M T) (N T) hm hn hMLT hNLT
    rw [inner_self_eq_norm_sq_to_K] at Hx Hy
    simp only [←Complex.ofReal_pow,Complex.ofReal_re] at Hx Hy
    exact ⟨by simpa [X,pow_two] using Hx,by simpa [Y,pow_two] using Hy,Hxy⟩
  · intro a b hab
    exact actualPalmDetourStrictPositive ρ hρ hρ1 p hp hpos hx hy
      (fun n=>actualPalmMarkedCylinderGraphVector ρ p (V n) (g n) (hg n))
      (fun n=>actualPalmMarkedCylinderGraphVector ρ p (W n) (h n) (hh n)) u v hU hV a b hab

#print axioms actualPalmMarkedTaggedKVVectorMomentBracket
end
end ASEPTwoPin
