import ASEPActualPalmMarkedCylinderBracketScaling
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedHistoryPairUniformError (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (s d:NNReal) (hd:0<d)
    (B:Set ActualPalmMarkedRealTimePath) (hB:B∈actualPalmMarkedPastEvents s)
    (f:ActualPalmMarkedState×ActualPalmMarkedState→ℝ) (g:ActualPalmMarkedState→ℝ)
    (hf:Measurable f) (hg:Measurable g) (U C:ℝ) (hU:0≤U) (hC:0≤C)
    (hfU:∀z,|f z|≤U) (hgU:∀z,|g z|≤U)
    (herror:∀u,|(∫z,f (u,z) ∂actualPalmMarkedMarkovKernel p hp (d:ℝ) d.2 u)-g u|≤C):
    |(∫a in B,f (actualPalmMarkedJointRegularization a s,actualPalmMarkedJointRegularization a (s+d))
        ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)-
      (∫a in B,g (actualPalmMarkedJointRegularization a s) ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)|≤C:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  obtain ⟨S,hs,hS,A,hA,rfl⟩:=hB
  let n:=actualPalmMarkedTimeSize S
  let τ:=actualPalmMarkedTimeGrid S ⟨s,hs⟩
  have hτ:StrictMono τ:=(actualPalmMarkedTimeGrid S ⟨s,hs⟩).strictMono
  have hs':τ (Fin.last n)=s:=actualPalmMarkedTimeGridLast S s hs hS
  let ν:=actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ.monotone
  haveI:IsProbabilityMeasure ν:=actualPalmMarkedFiniteGridProbability ρ hρ hρ1 p hp n τ hτ.monotone
  let K:=actualPalmMarkedMarkovKernel p hp (d:ℝ) d.2
  let K':Kernel (Fin (n+1)→ActualPalmMarkedState) ActualPalmMarkedState:=K.comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
  haveI:IsMarkovKernel K':=inferInstance
  let r:=fun a:ActualPalmMarkedRealTimePath=>(fun j=>actualPalmMarkedJointRegularization a (τ j))
  let r0:=fun a:ActualPalmMarkedRealTimePath=>(fun j=>actualPalmMarkedPathState a (τ j))
  let v:=fun a:ActualPalmMarkedRealTimePath=>(r a,actualPalmMarkedJointRegularization a (s+d))
  let v0:=fun a:ActualPalmMarkedRealTimePath=>(r0 a,actualPalmMarkedPathState a (s+d))
  let f':(Fin (n+1)→ActualPalmMarkedState)×ActualPalmMarkedState→ℝ:=
    (A×ˢuniv).indicator (fun z=>f (z.1 (Fin.last n),z.2))
  let g':(Fin (n+1)→ActualPalmMarkedState)→ℝ:=A.indicator (fun h=>g (h (Fin.last n)))
  have hf':Measurable f':=(hf.comp (((measurable_pi_apply _).comp measurable_fst).prodMk measurable_snd)).indicator (hA.prod MeasurableSet.univ)
  have hg':Measurable g':=(hg.comp (measurable_pi_apply _)).indicator hA
  have hfB:∀z,|f' z|≤U:=by intro z;unfold f';by_cases h:z.1∈A <;> simp [h,hfU,hU]
  have hgB:∀z,|g' z|≤U:=by intro z;unfold g';by_cases h:z∈A <;> simp [h,hgU,hU]
  have he:∀h,|(∫z,f' (h,z) ∂K' h)-g' h|≤C:=by
    intro h
    by_cases hh:h∈A
    · have hf0:(fun z=>f' (h,z))=fun z=>f (h (Fin.last n),z):=funext fun z=>by simp [f',hh]
      rw [hf0]
      simpa [g',hh,K',Kernel.comap_apply] using herror (h (Fin.last n))
    · have hf0:(fun z=>f' (h,z))=fun _=>0:=funext fun z=>by simp [f',hh]
      rw [hf0]
      simp [g',hh,hC]
  have H:=actualPalmKernelBoundedUniformError ν K' f' g' hf' hg' U C hU hC hfB hgB he
  have hr:Measurable r:=measurable_pi_lambda _ fun _=>actualPalmMarkedJointRegularizationMeasurable _
  have hr0:Measurable r0:=measurable_pi_lambda _ fun _=>actualPalmMarkedPathStateMeasurable _
  have hv:Measurable v:=hr.prodMk (actualPalmMarkedJointRegularizationMeasurable _)
  have hv0:Measurable v0:=hr0.prodMk (actualPalmMarkedPathStateMeasurable _)
  have hre:r=ᵐ[μ] r0:=by
    have HH:∀ᵐa∂μ,∀j,actualPalmMarkedJointRegularization a (τ j)=actualPalmMarkedPathState a (τ j):=by
      rw [ae_all_iff];exact fun j=>actualPalmMarkedJointModification ρ hρ hρ1 p hp hpos _
    filter_upwards [HH] with a ha
    exact funext ha
  have hve:v=ᵐ[μ] v0:=by
    filter_upwards [hre,actualPalmMarkedJointModification ρ hρ hρ1 p hp hpos (s+d)] with a ha hb
    exact Prod.ext ha hb
  have hr0law:Measure.map r0 μ=ν:=actualPalmMarkedRealTimeOrderedGrid ρ hρ hρ1 p hp n τ hτ
  have hv0law:Measure.map v0 μ=ν.compProd K':=by
    have hlt:τ (Fin.last n)<s+d:=by rw [hs'];exact lt_add_of_pos_right _ hd
    have HH:=actualPalmMarkedRealTimeNextJoint ρ hρ hρ1 p hp n τ hτ (s+d) hlt
    have ht0:((s+d:NNReal):ℝ)-(τ (Fin.last n):ℝ)=(d:ℝ):=by rw [hs',NNReal.coe_add];ring
    simp only [ht0] at HH
    exact HH
  have h1:(∫a in r ⁻¹' A,f (actualPalmMarkedJointRegularization a s,actualPalmMarkedJointRegularization a (s+d)) ∂μ)=∫z,f' z ∂ν.compProd K':=by
    rw [←integral_indicator (hA.preimage hr)]
    have hh:(r ⁻¹' A).indicator (fun a=>f (actualPalmMarkedJointRegularization a s,actualPalmMarkedJointRegularization a (s+d)))=(fun a=>f' (v a)):=by
      funext a
      by_cases h:r a∈A <;> simp [f',v,h,Set.indicator_of_mem,Set.indicator_of_notMem,r,hs']
    rw [hh]
    have hvE:(fun a=>f' (v a))=ᵐ[μ] (fun a=>f' (v0 a)):=hve.fun_comp f'
    rw [integral_congr_ae hvE,←integral_map hv0.aemeasurable hf'.stronglyMeasurable.aestronglyMeasurable,hv0law]
  have h2:(∫a in r ⁻¹' A,g (actualPalmMarkedJointRegularization a s) ∂μ)=∫h,g' h ∂ν:=by
    rw [←integral_indicator (hA.preimage hr)]
    have hh:(r ⁻¹' A).indicator (fun a=>g (actualPalmMarkedJointRegularization a s))=(fun a=>g' (r a)):=by
      funext a
      by_cases h:r a∈A <;> simp [g',h,Set.indicator_of_mem,Set.indicator_of_notMem,r,hs']
    have hrE:(fun a=>g' (r a))=ᵐ[μ] (fun a=>g' (r0 a)):=hre.fun_comp g'
    rw [hh,integral_congr_ae hrE,←integral_map hr0.aemeasurable hg'.stronglyMeasurable.aestronglyMeasurable,hr0law]
  change |(∫a in r ⁻¹' A,f (actualPalmMarkedJointRegularization a s,actualPalmMarkedJointRegularization a (s+d)) ∂μ)-
      (∫a in r ⁻¹' A,g (actualPalmMarkedJointRegularization a s) ∂μ)|≤C
  rw [h1,h2]
  exact H

#print axioms actualPalmMarkedHistoryPairUniformError
end
end ASEPTwoPin
