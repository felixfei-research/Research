import ASEPActualPalmCloudEnvAdditiveCrudeMaximal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmCloudEnergyDualAdditiveMaximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (f:GlobalCloudL2)
    (hf:actualPalmRealLp f=f)
    (C:ℝ) (hC:∀a:GlobalCloudL2×GlobalCloudL2,a∈(actualPalmCylinderGraph ρ (actualPalmSymmetricRate p)).topologicalClosure→
      ‖inner ℂ a.1 f‖^2≤C^2*actualPalmGraphEnergy a)
    (T:NNReal) (ε:ℝ) (hε:0<ε):
    (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |actualPalmCloudEnvAdditive ρ hρ hρ1 f t a| }≤
      ENNReal.ofReal (64*(T:ℝ)*C^2/ε^2):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let f:=f
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  have H (δ:ℝ) (hδ:0<δ):
      μ {a|∃t:NNReal,t≤T∧ε < |actualPalmCloudEnvAdditive ρ hρ hρ1 f t a| }≤
      ENNReal.ofReal (64*(T:ℝ)*(C^2+δ)/ε^2+(T:ℝ)*δ/(ε/2)):=by
    obtain ⟨V,g,hg,hR,herr,hD⟩:=actualPalmSymmetricDualRealCylinderApprox ρ hρ hρ1 p hp hpos f hf C hC δ hδ
    let G:=actualPalmEnvGeneratorObs ρ (actualPalmSymmetricRate p) V g
    let q:=actualPalmSupClosureL2Map ρ hρ hρ1 G
    let B:=f+q
    have hB:‖B‖≤δ:=by
      unfold B q G
      rw [actualPalmEnvGeneratorObsL2 ρ hρ hρ1 (actualPalmSymmetricRate p) V g hg]
      exact herr.le
    have h1:=actualPalmSymmetricCylinderAdditiveMaximal ρ hρ hρ1 p hp hpos V g hg hR T (ε/2) (by positivity)
    have h2:μ {a|∃t:NNReal,t≤T∧ε/2 < |actualPalmCloudEnvAdditive ρ hρ hρ1 B t a|}≤
      ENNReal.ofReal ((T:ℝ)*δ/(ε/2)) :=
      (actualPalmCloudEnvAdditiveCrudeMaximal ρ hρ hρ1 p hp hpos B T (ε/2) (by positivity)).trans
        (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB T.2) (by positivity)))
    let A:={a|∃t:NNReal,t≤T∧ε/2 < |actualPalmSymmetricCylinderAdditive ρ p V g t a|}
    let E:={a|∃t:NNReal,t≤T∧ε/2 < |actualPalmCloudEnvAdditive ρ hρ hρ1 B t a|}
    have hEqAE:∀ᵐa ∂μ,∀t:NNReal,actualPalmCloudEnvAdditive ρ hρ hρ1 f t a=
        actualPalmSymmetricCylinderAdditive ρ p V g t a+actualPalmCloudEnvAdditive ρ hρ hρ1 B t a:=by
      filter_upwards [actualPalmCloudEnvAdditiveSubAllAE ρ hρ hρ1 p hp hpos B q,
        actualPalmCloudEnvAdditiveSupAllAE ρ hρ hρ1 p hp hpos G] with a ha hb
      intro t
      have hq:B-q=f:=by simp [B]
      rw [hq] at ha
      rw [ha t,hb t]
      change _= -actualPalmEnvObsAdditive G t a+_
      ring
    have hIncl:∀ᵐa ∂μ,a∈{a|∃t:NNReal,t≤T∧ε < |actualPalmCloudEnvAdditive ρ hρ hρ1 f t a|}→a∈A∪E:=by
      filter_upwards [hEqAE] with a he ha
      obtain ⟨t,ht,hta⟩:=ha
      by_contra hno
      have hA:|actualPalmSymmetricCylinderAdditive ρ p V g t a|≤ε/2:=by
        apply le_of_not_gt;intro e;exact hno (Or.inl ⟨t,ht,e⟩)
      have hE:|actualPalmCloudEnvAdditive ρ hρ hρ1 B t a|≤ε/2:=by
        apply le_of_not_gt;intro e;exact hno (Or.inr ⟨t,ht,e⟩)
      rw [he t] at hta
      linarith [abs_add_le (actualPalmSymmetricCylinderAdditive ρ p V g t a) (actualPalmCloudEnvAdditive ρ hρ hρ1 B t a)]
    apply (measure_mono_ae hIncl).trans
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


#print axioms actualPalmCloudEnergyDualAdditiveMaximal
end
end ASEPTwoPin
