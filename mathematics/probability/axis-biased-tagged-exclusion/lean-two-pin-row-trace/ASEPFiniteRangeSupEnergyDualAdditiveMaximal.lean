import ASEPFiniteRangeEnvObservableCrudeMaximal
open scoped NNReal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeEnvObsAdditiveAdd (D:Finset Site) (F G:actualPalmCylinderSupClosure) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    asepFiniteRangeEnvObsAdditive D (F+G) t a=asepFiniteRangeEnvObsAdditive D F t a+asepFiniteRangeEnvObsAdditive D G t a:=by
  unfold asepFiniteRangeEnvObsAdditive
  have he:∀v:ℝ,asepFiniteRangeMarkedEnvRealObs D (F+G) a v.toNNReal=
      asepFiniteRangeMarkedEnvRealObs D F a v.toNNReal+asepFiniteRangeMarkedEnvRealObs D G a v.toNNReal:=by
    intro v
    unfold asepFiniteRangeMarkedEnvRealObs
    change ((F.1 _+G.1 _):ℂ).re=_
    exact Complex.add_re _ _
  simp_rw [he]
  exact intervalIntegral.integral_add (asepFiniteRangeEnvObsIntervalIntegrable D F a 0 t) (asepFiniteRangeEnvObsIntervalIntegrable D G a 0 t)

theorem asepFiniteRangeEnvGeneratorObsL2 (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    actualPalmSupClosureL2Map ρ hρ hρ1 (asepFiniteRangeEnvGeneratorObs D ρ p V g)=asepFiniteRangeCylinderGeneratorLp ρ D p V g hg:=by
  unfold asepFiniteRangeEnvGeneratorObs asepFiniteRangeCylinderGeneratorLp
  exact actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (asepFiniteRangeCylinderGeneratorSupport ρ D p V g hg)

theorem asepFiniteRangeSupEnergyDualAdditiveMaximal (D:Finset Site) (hD:∀z∈D,z≠0) (hSym:∀z,-z∈D↔z∈D) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (F:actualPalmCylinderSupClosure)
    (hf:actualPalmRealLp (actualPalmSupClosureL2Map ρ hρ hρ1 F)=actualPalmSupClosureL2Map ρ hρ hρ1 F)
    (C:ℝ) (hC:∀a:GlobalCloudL2×GlobalCloudL2,a∈(asepFiniteRangeCylinderGraph ρ D (asepFiniteRangeSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 (actualPalmSupClosureL2Map ρ hρ hρ1 F)‖^2≤C^2*actualPalmGraphEnergy a)
    (T:NNReal) (ε:ℝ) (hε:0<ε):
    (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |asepFiniteRangeEnvObsAdditive D F t a| }≤
      ENNReal.ofReal (64*(T:ℝ)*C^2/ε^2):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let f:=actualPalmSupClosureL2Map ρ hρ hρ1 F
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  have H (δ:ℝ) (hδ:0<δ):
      μ {a|∃t:NNReal,t≤T∧ε < |asepFiniteRangeEnvObsAdditive D F t a| }≤
      ENNReal.ofReal (64*(T:ℝ)*(C^2+δ)/ε^2+(T:ℝ)*δ/(ε/2)):=by
    obtain ⟨V,g,hg,hR,herr,hEn⟩:=asepFiniteRangeSymmetricDualRealCylinderApprox D hD hSym ρ hρ hρ1 p hp hpos f hf C hC δ hδ
    let G:=asepFiniteRangeEnvGeneratorObs D ρ (asepFiniteRangeSymmetricRate p) V g
    let B:=F+G
    have hB:‖actualPalmSupClosureL2Map ρ hρ hρ1 B‖≤δ:=by
      unfold B G
      rw [map_add,asepFiniteRangeEnvGeneratorObsL2 D ρ hρ hρ1 (asepFiniteRangeSymmetricRate p) V g hg]
      exact herr.le
    have h1:=asepFiniteRangeSymmetricCylinderAdditiveMaximal D hD hSym ρ hρ hρ1 p hp hpos V g hg hR T (ε/2) (by positivity)
    have h2:=asepFiniteRangeEnvObsCrudeMaximal D hD ρ hρ hρ1 p hp hpos B δ hδ hB T (ε/2) (by positivity)
    let A:={a|∃t:NNReal,t≤T∧ε/2 < |asepFiniteRangeSymmetricCylinderAdditive D ρ p V g t a|}
    let E:={a|∃t:NNReal,t≤T∧ε/2 < |asepFiniteRangeEnvObsAdditive D B t a|}
    have hIncl:{a|∃t:NNReal,t≤T∧ε < |asepFiniteRangeEnvObsAdditive D F t a|}⊆A∪E:=by
      intro a ha
      obtain ⟨t,ht,hta⟩:=ha
      by_contra hno
      have hA:|asepFiniteRangeSymmetricCylinderAdditive D ρ p V g t a|≤ε/2:=by
        apply le_of_not_gt;intro e;exact hno (Or.inl ⟨t,ht,e⟩)
      have hE:|asepFiniteRangeEnvObsAdditive D B t a|≤ε/2:=by
        apply le_of_not_gt;intro e;exact hno (Or.inr ⟨t,ht,e⟩)
      have hEq:asepFiniteRangeEnvObsAdditive D F t a=asepFiniteRangeSymmetricCylinderAdditive D ρ p V g t a+asepFiniteRangeEnvObsAdditive D B t a:=by
        unfold B
        rw [asepFiniteRangeEnvObsAdditiveAdd]
        change asepFiniteRangeEnvObsAdditive D F t a= -asepFiniteRangeEnvObsAdditive D G t a+(asepFiniteRangeEnvObsAdditive D F t a+asepFiniteRangeEnvObsAdditive D G t a)
        ring
      rw [hEq] at hta
      linarith [abs_add_le (asepFiniteRangeSymmetricCylinderAdditive D ρ p V g t a) (asepFiniteRangeEnvObsAdditive D B t a)]
    apply (measure_mono hIncl).trans
    apply (measure_union_le A E).trans
    apply (add_le_add h1 h2).trans
    have hB':16*(T:ℝ)*actualPalmGraphEnergy (actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)/(ε/2)^2≤64*(T:ℝ)*(C^2+δ)/ε^2:=by
      calc
        _≤16*(T:ℝ)*(C^2+δ)/(ε/2)^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hEn.le (by positivity)) (sq_nonneg _)
        _=_:=by ring
    apply (add_le_add_right (ENNReal.ofReal_le_ofReal hB') _).trans
    rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
  have hlim:Tendsto (fun δ:ℝ=>ENNReal.ofReal (64*(T:ℝ)*(C^2+δ)/ε^2+(T:ℝ)*δ/(ε/2))) (𝓝[>] 0)
    (𝓝 (ENNReal.ofReal (64*(T:ℝ)*C^2/ε^2))):=by
    have hc:Continuous (fun δ:ℝ=>64*(T:ℝ)*(C^2+δ)/ε^2+(T:ℝ)*δ/(ε/2)):=by fun_prop
    have hcont:Continuous (fun δ:ℝ=>ENNReal.ofReal (64*(T:ℝ)*(C^2+δ)/ε^2+(T:ℝ)*δ/(ε/2))):=ENNReal.continuous_ofReal.comp hc
    have H:=hcont.continuousAt (x:=(0:ℝ)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    simpa only [add_zero,mul_zero,zero_div] using H
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (by filter_upwards [self_mem_nhdsWithin] with δ hδ;exact H δ hδ)

#print axioms asepFiniteRangeEnvObsAdditiveAdd
#print axioms asepFiniteRangeEnvGeneratorObsL2
#print axioms asepFiniteRangeSupEnergyDualAdditiveMaximal
end
end ASEPTwoPin
