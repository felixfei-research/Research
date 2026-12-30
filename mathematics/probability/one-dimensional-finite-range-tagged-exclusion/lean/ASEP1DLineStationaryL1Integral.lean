import ASEP1DRankCorrectedCoefficientLimitNonnegative
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem lineStationaryL1_integrable_prod (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (g:(ℤ→Bool)→ℝ) (hg:Measurable g)
    (hI:Integrable g (palmMeasure ρ hρ hρ1)) (s t:NNReal):
    Integrable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>g (lineObserved m S z.1 z.2.toNNReal))
      ((pathLaw S ρ hρ hρ1 p hp).prod (volume.restrict (Ioc (s:ℝ) (t:ℝ)))):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let ν:=volume.restrict (Ioc (s:ℝ) (t:ℝ))
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  let f:=fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>g (lineObserved m S z.1 z.2.toNNReal)
  have hN:Measurable Real.toNNReal:=by fun_prop
  have hShift:Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(z.1,z.2.toNNReal)):=measurable_fst.prodMk (hN.comp measurable_snd)
  have hObs:Measurable (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>lineObserved m S z.1 z.2.toNNReal):=by
    change Measurable ((Function.uncurry (lineObserved m S)) ∘ (fun z:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)×ℝ=>(z.1,z.2.toNNReal)))
    exact (lineObserved_jointMeasurable m S).comp hShift
  have hf:Measurable f:=hg.comp hObs
  apply (integrable_prod_iff' hf.stronglyMeasurable.aestronglyMeasurable).mpr
  constructor
  · exact Eventually.of_forall fun v=>((lineObservedMP m S hS ρ hρ hρ1 p hp hpos v.toNNReal).integrable_comp hg.stronglyMeasurable.aestronglyMeasurable).mpr hI
  · have he:∀v:ℝ,(∫a,‖f (a,v)‖∂μ)=∫η,‖g η‖∂palmMeasure ρ hρ hρ1:=by
      intro v
      have MP:=lineObservedMP m S hS ρ hρ hρ1 p hp hpos v.toNNReal
      change (∫a,‖g (lineObserved m S a v.toNNReal)‖∂μ)=_
      have hmap:AEStronglyMeasurable (fun η=>‖g η‖) (Measure.map (fun a=>lineObserved m S a v.toNNReal) μ):=hg.norm.stronglyMeasurable.aestronglyMeasurable
      have H:=integral_map MP.measurable.aemeasurable hmap
      rw [MP.map_eq] at H
      exact H.symm
    change Integrable (fun v=>∫a,‖f (a,v)‖∂μ) ν
    simp_rw [he]
    exact integrable_const _
theorem lineStationaryL1_integral_mean (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (g:(ℤ→Bool)→ℝ) (hg:Measurable g)
    (hI:Integrable g (palmMeasure ρ hρ hρ1)) (s t:NNReal) (hst:s≤t):
    Integrable (fun a=>∫v in (s:ℝ)..(t:ℝ),g (lineObserved m S a v.toNNReal)) (pathLaw S ρ hρ hρ1 p hp)∧
    (∫a,(∫v in (s:ℝ)..(t:ℝ),g (lineObserved m S a v.toNNReal))∂pathLaw S ρ hρ hρ1 p hp)=
       ((t:ℝ)-(s:ℝ))*(∫η,g η∂palmMeasure ρ hρ hρ1):=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let ν:=volume.restrict (Ioc (s:ℝ) (t:ℝ))
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  haveI:IsFiniteMeasure ν:=by unfold ν;infer_instance
  let f:=fun a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)=>fun v:ℝ=>g (lineObserved m S a v.toNNReal)
  have HF:Integrable (Function.uncurry f) (μ.prod ν):=lineStationaryL1_integrable_prod m S hS ρ hρ hρ1 p hp hpos g hg hI s t
  have he:∀v:ℝ,(∫a,f a v∂μ)=∫η,g η∂palmMeasure ρ hρ hρ1:=by
    intro v
    have MP:=lineObservedMP m S hS ρ hρ hρ1 p hp hpos v.toNNReal
    change (∫a,g (lineObserved m S a v.toNNReal)∂μ)=_
    have hmap:AEStronglyMeasurable g (Measure.map (fun a=>lineObserved m S a v.toNNReal) μ):=hg.stronglyMeasurable.aestronglyMeasurable
    have H:=integral_map MP.measurable.aemeasurable hmap
    rw [MP.map_eq] at H
    exact H.symm
  simp_rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
  refine ⟨HF.integral_prod_left,?_⟩
  change (∫a,(∫v,f a v∂ν)∂μ)=_
  rw [integral_integral_swap HF]
  simp_rw [he,integral_const,smul_eq_mul]
  unfold ν Measure.real
  rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]
#print axioms lineStationaryL1_integrable_prod
#print axioms lineStationaryL1_integral_mean
end
end ASEP1D
