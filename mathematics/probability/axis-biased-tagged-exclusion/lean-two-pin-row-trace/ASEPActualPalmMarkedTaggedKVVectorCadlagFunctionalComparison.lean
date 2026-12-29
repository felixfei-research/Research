import ASEPActualPalmMarkedTaggedKVVectorCadlagCrossBracket
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedTaggedKVVectorCadlagFunctionalComparison (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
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
      (∀ᵐa∂μ,B 0 a=0∧C 0 a=0∧E 0 a=0∧Continuous (fun t=>B t a)∧Continuous (fun t=>C t a)∧Continuous (fun t=>E t a)∧Monotone (fun t=>B t a)∧Monotone (fun t=>C t a))∧
      (∀S:NNReal,∀ε:ℝ,0<ε→
        Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*B (T*(s:ℝ)).toNNReal a-‖U‖^2*(s:ℝ)| }) atTop (𝓝 0)∧
        Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*C (T*(s:ℝ)).toNNReal a-‖V‖^2*(s:ℝ)| }) atTop (𝓝 0)∧
        Tendsto (fun T:ℝ=>μ {a|∃s:NNReal,s≤S∧ε < |T⁻¹*E (T*(s:ℝ)).toNNReal a-(inner ℂ U V).re*(s:ℝ)| }) atTop (𝓝 0))∧
      (∀ε η:ℝ,0<ε→0<η→∃T₀:NNReal,0<T₀∧∀T≥T₀,
        ∃H:ActualPalmMarkedRealTimePath→ℝ≥0∞,Measurable H∧
          (∀ᵐa∂μ,ENNReal.ofReal ((T:ℝ)⁻¹)*actualPalmVectorLargeJumpSquareSum (fun t=>X t a) (fun t=>Y t a) T (ε*Real.sqrt T)≤H a)∧
          (∫⁻a,H a ∂μ)≤ENNReal.ofReal η)∧
      (∀ε:ℝ,0<ε→Tendsto (fun T:NNReal=>μ {a|∃t:NNReal,t≤T∧ε*Real.sqrt (T:ℝ) <
        max |actualPalmMarkedCenteredAxisDisplacement ρ p 0 t a-X t a|
            |actualPalmMarkedCenteredAxisDisplacement ρ p 1 t a-Y t a|}) atTop (𝓝 0))∧
      (∀a b:ℝ,0≤a^2*‖U‖^2+2*a*b*(inner ℂ U V).re+b^2*‖V‖^2) :=by
  intro μ
  obtain ⟨X,Y,B,C,E,u,v,hX,hY,hXY,hXB,hYC,hXE,hAd,hCad,hBC,hBS,hXL,hYL,hR,hPSD⟩:=
    actualPalmMarkedTaggedKVVectorCadlagCrossBracket ρ hρ hρ1 p hp hpos hx hy hv
  refine ⟨X,Y,B,C,E,u,v,hX,hY,hXY,hXB,hYC,hXE,hAd,hCad,hBC,hBS,
    actualPalmMarkedVectorLindeberg μ X Y hXL hYL,?_,hPSD⟩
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

#print axioms actualPalmMarkedTaggedKVVectorCadlagFunctionalComparison
end
end ASEPTwoPin
