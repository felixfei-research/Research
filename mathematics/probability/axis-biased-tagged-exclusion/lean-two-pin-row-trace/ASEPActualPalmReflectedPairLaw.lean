import ASEPActualPalmReflectedPairIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmFiniteCylinderMeasureExt (μ ν:Measure ActualPalmConfig) [IsFiniteMeasure μ]
    (h:∀s,ActualPalmCylinderSet s→μ s=ν s):μ=ν:=by
  apply Measure.ext_of_generateFrom_of_iUnion {s|ActualPalmCylinderSet s} (fun _:ℕ=>univ) actualPalmCylinderGenerate actualPalmCylinderPiSystem
  · change (⋃_:ℕ,(univ:Set ActualPalmConfig))=univ;ext η;simp
  · intro i;exact ⟨∅,fun _ _ _=>Iff.rfl⟩
  · intro i;exact measure_ne_top _ _
  · exact h

theorem actualPalmFiniteCylinderPairMeasureExt (μ ν:Measure (ActualPalmConfig×ActualPalmConfig)) [IsFiniteMeasure μ]
    (h:∀s t,ActualPalmCylinderSet s→ActualPalmCylinderSet t→μ (s×ˢt)=ν (s×ˢt)):μ=ν:=by
  have hR (s:Set ActualPalmConfig) (hs:ActualPalmCylinderSet s) :
      Measure.map Prod.snd (μ.restrict (Prod.fst ⁻¹' s))=
      Measure.map Prod.snd (ν.restrict (Prod.fst ⁻¹' s)):=by
    apply actualPalmFiniteCylinderMeasureExt
    intro t ht
    have htm:=actualPalmCylinderSetMeasurable ht
    rw [Measure.map_apply measurable_snd htm,Measure.map_apply measurable_snd htm,
      Measure.restrict_apply (measurable_snd htm),Measure.restrict_apply (measurable_snd htm)]
    rw [show Prod.snd ⁻¹' t ∩ Prod.fst ⁻¹' s=s×ˢt from by ext z; simp [and_comm]]
    exact h s t hs ht
  have hL (t:Set ActualPalmConfig) (ht:MeasurableSet t):
      Measure.map Prod.fst (μ.restrict (Prod.snd ⁻¹' t))=
      Measure.map Prod.fst (ν.restrict (Prod.snd ⁻¹' t)):=by
    apply actualPalmFiniteCylinderMeasureExt
    intro s hs
    have hsm:=actualPalmCylinderSetMeasurable hs
    have H:=congrArg (fun m:Measure ActualPalmConfig=>m t) (hR s hs)
    dsimp only at H
    rw [Measure.map_apply measurable_snd ht,Measure.map_apply measurable_snd ht,
      Measure.restrict_apply (measurable_snd ht),Measure.restrict_apply (measurable_snd ht)] at H
    rw [Measure.map_apply measurable_fst hsm,Measure.map_apply measurable_fst hsm,
      Measure.restrict_apply (measurable_fst hsm),Measure.restrict_apply (measurable_fst hsm),inter_comm]
    exact H
  apply Measure.ext_prod
  intro s t hs ht
  have H:=congrArg (fun m:Measure ActualPalmConfig=>m s) (hL t ht)
  dsimp only at H
  rw [Measure.map_apply measurable_fst hs,Measure.map_apply measurable_fst hs,
    Measure.restrict_apply (measurable_fst hs),Measure.restrict_apply (measurable_fst hs)] at H
  exact H

theorem actualPalmKernelReflectedPairLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (t:ℝ) (ht:0≤t):
    Measure.map Prod.swap ((actualPalmBernoulliMeasure ρ hρ hρ1).compProd (actualPalmMarkovKernel ρ hρ hρ1 p hp t ht))=
      (actualPalmBernoulliMeasure ρ hρ hρ1).compProd (actualPalmMarkovKernel ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp) t ht):=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  let K:=actualPalmMarkovKernel ρ hρ hρ1 p hp t ht
  let R:=actualPalmMarkovKernel ρ hρ hρ1 (actualPalmReflectRate p) (actualPalmReflectRateNonneg p hp) t ht
  change Measure.map Prod.swap (μ.compProd K)=μ.compProd R
  haveI:IsProbabilityMeasure (μ.compProd K):=inferInstance
  haveI:IsProbabilityMeasure (μ.compProd R):=inferInstance
  haveI:IsProbabilityMeasure (Measure.map Prod.swap (μ.compProd K)):=⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ,preimage_univ,measure_univ]⟩
  apply actualPalmFiniteCylinderPairMeasureExt
  intro s v hs hv
  rw [Measure.map_apply measurable_swap ((actualPalmCylinderSetMeasurable hs).prod (actualPalmCylinderSetMeasurable hv))]
  rw [show Prod.swap ⁻¹' (s×ˢv)=v×ˢs from by ext z; simp [and_comm]]
  let F:=actualPalmCylinderIndicator v hv
  let G:=actualPalmCylinderIndicator s hs
  have hF:∀η,(F.1 η).im=0:=by intro η;change ((if η∈v then (1:ℂ) else 0)).im=0;split_ifs <;> simp
  have hG:∀η,(G.1 η).im=0:=by intro η;change ((if η∈s then (1:ℂ) else 0)).im=0;split_ifs <;> simp
  have H:=actualPalmKernelReflectedRealPairIntegral ρ hρ hρ1 p hp hpos t ht F G hF hG
  have hf:∀ z:ActualPalmConfig×ActualPalmConfig,(F.1 z.1).re*(G.1 z.2).re=(v×ˢs).indicator (fun _=>1:ActualPalmConfig×ActualPalmConfig→ℝ) z:=by
    intro z
    change (if z.1∈v then (1:ℂ) else 0).re*(if z.2∈s then (1:ℂ) else 0).re=_
    by_cases h₁:z.1∈v <;> by_cases h₂:z.2∈s <;> simp [h₁,h₂,Set.indicator]
  have hg:∀ z:ActualPalmConfig×ActualPalmConfig,(G.1 z.1).re*(F.1 z.2).re=(s×ˢv).indicator (fun _=>1:ActualPalmConfig×ActualPalmConfig→ℝ) z:=by
    intro z
    change (if z.1∈s then (1:ℂ) else 0).re*(if z.2∈v then (1:ℂ) else 0).re=_
    by_cases h₁:z.1∈s <;> by_cases h₂:z.2∈v <;> simp [h₁,h₂,Set.indicator]
  simp_rw [hf,hg] at H
  change (∫z:ActualPalmConfig×ActualPalmConfig,(v×ˢs).indicator (1:ActualPalmConfig×ActualPalmConfig→ℝ) z ∂μ.compProd K)= (∫z:ActualPalmConfig×ActualPalmConfig,(s×ˢv).indicator (1:ActualPalmConfig×ActualPalmConfig→ℝ) z ∂μ.compProd R) at H
  rw [integral_indicator_one ((actualPalmCylinderSetMeasurable hv).prod (actualPalmCylinderSetMeasurable hs)),
    integral_indicator_one ((actualPalmCylinderSetMeasurable hs).prod (actualPalmCylinderSetMeasurable hv)),measureReal_def,measureReal_def] at H
  exact (ENNReal.toReal_eq_toReal_iff _ _).mp H |>.resolve_right (by simp [measure_ne_top])

#print axioms actualPalmFiniteCylinderMeasureExt
#print axioms actualPalmFiniteCylinderPairMeasureExt
#print axioms actualPalmKernelReflectedPairLaw
end
end ASEPTwoPin
