import ASEPActualPalmEnvObservableCrudeMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmEnvObsAdditiveAdd (F G:actualPalmCylinderSupClosure) (t:NNReal) (a:ActualPalmMarkedRealTimePath):
    actualPalmEnvObsAdditive (F+G) t a=actualPalmEnvObsAdditive F t a+actualPalmEnvObsAdditive G t a:=by
  unfold actualPalmEnvObsAdditive
  have he:∀v:ℝ,actualPalmMarkedEnvRealObs (F+G) a v.toNNReal=
      actualPalmMarkedEnvRealObs F a v.toNNReal+actualPalmMarkedEnvRealObs G a v.toNNReal:=by
    intro v
    unfold actualPalmMarkedEnvRealObs
    change ((F.1 _+G.1 _):ℂ).re=_
    exact Complex.add_re _ _
  simp_rw [he]
  exact intervalIntegral.integral_add (actualPalmEnvObsIntervalIntegrable F a 0 t) (actualPalmEnvObsIntervalIntegrable G a 0 t)

theorem actualPalmEnvGeneratorObsL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (V:Finset Site)
    (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    actualPalmSupClosureL2Map ρ hρ hρ1 (actualPalmEnvGeneratorObs ρ p V g)=actualPalmCylinderGeneratorLp ρ p V g hg:=by
  unfold actualPalmEnvGeneratorObs actualPalmCylinderGeneratorLp
  exact actualPalmSupCylinderClosedVectorL2 ρ hρ hρ1 _ _ (actualPalmCylinderGeneratorSupport ρ p V g hg)

theorem actualPalmSupEnergyDualAdditiveMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (F:actualPalmCylinderSupClosure)
    (hf:actualPalmRealLp (actualPalmSupClosureL2Map ρ hρ hρ1 F)=actualPalmSupClosureL2Map ρ hρ hρ1 F)
    (C:ℝ) (hC:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 (actualPalmSupClosureL2Map ρ hρ hρ1 F)‖^2≤C^2*actualPalmGraphEnergy a)
    (T:NNReal) (ε:ℝ) (hε:0<ε):
    (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |actualPalmEnvObsAdditive F t a| }≤
      ENNReal.ofReal (64*(T:ℝ)*C^2/ε^2):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let f:=actualPalmSupClosureL2Map ρ hρ hρ1 F
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  have H (δ:ℝ) (hδ:0<δ):
      μ {a|∃t:NNReal,t≤T∧ε < |actualPalmEnvObsAdditive F t a| }≤
      ENNReal.ofReal (64*(T:ℝ)*(C^2+δ)/ε^2+(T:ℝ)*δ/(ε/2)):=by
    obtain ⟨V,g,hg,hR,herr,hD⟩:=actualPalmSymmetricDualRealCylinderApprox ρ hρ hρ1 p hp hpos f hf C hC δ hδ
    let G:=actualPalmEnvGeneratorObs ρ (actualPalmSymmetricRate p) V g
    let B:=F+G
    have hB:‖actualPalmSupClosureL2Map ρ hρ hρ1 B‖≤δ:=by
      unfold B G
      rw [map_add,actualPalmEnvGeneratorObsL2 ρ hρ hρ1 (actualPalmSymmetricRate p) V g hg]
      exact herr.le
    have h1:=actualPalmSymmetricCylinderAdditiveMaximal ρ hρ hρ1 p hp hpos V g hg hR T (ε/2) (by positivity)
    have h2:=actualPalmEnvObsCrudeMaximal ρ hρ hρ1 p hp hpos B δ hδ hB T (ε/2) (by positivity)
    let A:={a|∃t:NNReal,t≤T∧ε/2 < |actualPalmSymmetricCylinderAdditive ρ p V g t a|}
    let E:={a|∃t:NNReal,t≤T∧ε/2 < |actualPalmEnvObsAdditive B t a|}
    have hIncl:{a|∃t:NNReal,t≤T∧ε < |actualPalmEnvObsAdditive F t a|}⊆A∪E:=by
      intro a ha
      obtain ⟨t,ht,hta⟩:=ha
      by_contra hno
      have hA:|actualPalmSymmetricCylinderAdditive ρ p V g t a|≤ε/2:=by
        apply le_of_not_gt;intro e;exact hno (Or.inl ⟨t,ht,e⟩)
      have hE:|actualPalmEnvObsAdditive B t a|≤ε/2:=by
        apply le_of_not_gt;intro e;exact hno (Or.inr ⟨t,ht,e⟩)
      have hEq:actualPalmEnvObsAdditive F t a=actualPalmSymmetricCylinderAdditive ρ p V g t a+actualPalmEnvObsAdditive B t a:=by
        unfold B
        rw [actualPalmEnvObsAdditiveAdd]
        change actualPalmEnvObsAdditive F t a= -actualPalmEnvObsAdditive G t a+(actualPalmEnvObsAdditive F t a+actualPalmEnvObsAdditive G t a)
        ring
      rw [hEq] at hta
      linarith [abs_add_le (actualPalmSymmetricCylinderAdditive ρ p V g t a) (actualPalmEnvObsAdditive B t a)]
    apply (measure_mono hIncl).trans
    apply (measure_union_le A E).trans
    apply (add_le_add h1 h2).trans
    have hB':16*(T:ℝ)*actualPalmGraphEnergy (actualPalmCylinderLp V g hg,actualPalmCylinderGeneratorLp ρ p V g hg)/(ε/2)^2≤64*(T:ℝ)*(C^2+δ)/ε^2:=by
      calc
        _≤16*(T:ℝ)*(C^2+δ)/(ε/2)^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD.le (by positivity)) (sq_nonneg _)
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

#print axioms actualPalmEnvObsAdditiveAdd
#print axioms actualPalmEnvGeneratorObsL2
#print axioms actualPalmSupEnergyDualAdditiveMaximal
end
end ASEPTwoPin
