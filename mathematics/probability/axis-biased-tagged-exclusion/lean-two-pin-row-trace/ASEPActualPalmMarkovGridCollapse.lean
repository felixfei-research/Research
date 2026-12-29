import ASEPActualPalmCountableChainMarkov
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6500000

theorem actualMarkovHistoryCollapse {A B:Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ:Measure A) [IsProbabilityMeasure μ] (S:A→B) (hS:Measurable S)
    (K L:Kernel B B) [IsMarkovKernel K] [IsMarkovKernel L]:
    Measure.map (fun q:(A×B)×B=>(q.1.1,q.2))
      ((μ.compProd (K.comap S hS)).compProd (L.comap Prod.snd measurable_snd))=
    μ.compProd ((L.comp K).comap S hS):=by
  let K':Kernel A B:=K.comap S hS
  let L':Kernel (A×B) B:=L.comap Prod.snd measurable_snd
  haveI:IsMarkovKernel K':=inferInstance
  haveI:IsMarkovKernel L':=inferInstance
  let f:=fun q:(A×B)×B=>(q.1.1,q.2)
  have hf:Measurable f:=(measurable_fst.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hf hs,Measure.compProd_apply (hs.preimage hf),Measure.compProd_apply hs]
  have he:∀q:A×B,Prod.mk q ⁻¹' (f ⁻¹' s)=Prod.mk q.1 ⁻¹' s:=by intro q;rfl
  let FF:=fun q:A×B=>(L' q) (Prod.mk q ⁻¹' (f ⁻¹' s))
  have hFF:Measurable FF:=Kernel.measurable_kernel_prodMk_left (κ:=L') (hs.preimage hf)
  change (∫⁻q,FF q ∂μ.compProd K')=_
  rw [Measure.lintegral_compProd hFF]
  apply lintegral_congr
  intro a
  unfold FF
  simp_rw [he]
  unfold L' K'
  simp_rw [Kernel.comap_apply]
  rw [Kernel.comp_apply' L K (S a) (hs.preimage measurable_prod_mk_left)]

theorem actualPalmTwoGridCollapse (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    {A:Type*} [MeasurableSpace A] (μ:Measure A) [IsProbabilityMeasure μ] (S:A→ActualPalmConfig) (hS:Measurable S)
    (t u:ℝ) (ht:0≤t) (hu:0≤u):
    Measure.map (fun q:(A×ActualPalmConfig)×ActualPalmConfig=>(q.1.1,q.2))
      ((μ.compProd ((actualPalmMarkovKernel ρ hρ hρ1 p hp t ht).comap S hS)).compProd
        ((actualPalmMarkovKernel ρ hρ hρ1 p hp u hu).comap Prod.snd measurable_snd))=
    μ.compProd ((actualPalmMarkovKernel ρ hρ hρ1 p hp (t+u) (add_nonneg ht hu)).comap S hS):=by
  rw [actualMarkovHistoryCollapse,actualPalmMarkovKernelComp]

#print axioms actualMarkovHistoryCollapse
#print axioms actualPalmTwoGridCollapse
end
end ASEPTwoPin
