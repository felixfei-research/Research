import ASEPActualPalmMarkovGridCollapse
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualMarkovHistoryProjection {A A' B:Type*} [MeasurableSpace A] [MeasurableSpace A'] [MeasurableSpace B]
    (μ:Measure A) [IsProbabilityMeasure μ] (F:A→A') (hF:Measurable F) (S':A'→B) (hS':Measurable S')
    (K:Kernel B B) [IsMarkovKernel K]:
    Measure.map (fun q:A×B=>(F q.1,q.2)) (μ.compProd (K.comap (S'∘F) (hS'.comp hF)))=
      (Measure.map F μ).compProd (K.comap S' hS'):=by
  let K':Kernel A' B:=K.comap S' hS'
  let K'':Kernel A B:=K.comap (S'∘F) (hS'.comp hF)
  haveI:IsMarkovKernel K':=inferInstance
  haveI:IsMarkovKernel K'':=inferInstance
  haveI:IsProbabilityMeasure (Measure.map F μ):=⟨by rw [Measure.map_apply hF MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  let h:=fun q:A×B=>(F q.1,q.2)
  have hh:Measurable h:=(hF.comp measurable_fst).prodMk measurable_snd
  ext s hs
  rw [Measure.map_apply hh hs,Measure.compProd_apply (hs.preimage hh),Measure.compProd_apply hs]
  let g:=fun a':A'=>(K' a') (Prod.mk a' ⁻¹' s)
  have hg:Measurable g:=Kernel.measurable_kernel_prodMk_left (κ:=K') hs
  rw [lintegral_map hg hF]
  apply lintegral_congr
  intro a
  unfold g K'
  simp_rw [Kernel.comap_apply]
  rfl

theorem actualMarkovHistoryForget {A B:Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ:Measure A) [IsProbabilityMeasure μ] (S:A→B) (hS:Measurable S)
    (K:Kernel B B) [IsMarkovKernel K]:
    Measure.map Prod.snd (μ.compProd (K.comap S hS))=(Measure.map S μ).bind K:=by
  haveI:IsProbabilityMeasure (Measure.map S μ):=⟨by rw [Measure.map_apply hS MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  ext s hs
  rw [Measure.map_apply measurable_snd hs,Measure.compProd_apply (measurable_snd hs),Measure.bind_apply hs K.measurable.aemeasurable]
  have he:∀a:A,Prod.mk a ⁻¹' (Prod.snd ⁻¹' s)=s:=fun a=>rfl
  simp_rw [he,Kernel.comap_apply]
  rw [lintegral_map (K.measurable_coe hs) hS]

#print axioms actualMarkovHistoryProjection
#print axioms actualMarkovHistoryForget
end
end ASEPTwoPin
