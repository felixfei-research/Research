import ASEPFiniteRangeMarkedCylinderBracketScaling
import ASEPActualPalmMarkedHistoryPairUniformError
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedHistoryPairUniformError (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (s d:NNReal) (hd:0<d)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hB:B∈asepFiniteRangeMarkedPastEvents D s)
    (f:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)→ℝ) (g:(ASEPFiniteRangeMarkedState D)→ℝ)
    (hf:Measurable f) (hg:Measurable g) (U C:ℝ) (hU:0≤U) (hC:0≤C)
    (hfU:∀z,|f z|≤U) (hgU:∀z,|g z|≤U)
    (herror:∀u,|(∫z,f (u,z) ∂asepFiniteRangeMarkedMarkovKernel D p hp (d:ℝ) d.2 u)-g u|≤C):
    |(∫a in B,f (asepFiniteRangeMarkedJointRegularization D a s,asepFiniteRangeMarkedJointRegularization D a (s+d))
        ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)-
      (∫a in B,g (asepFiniteRangeMarkedJointRegularization D a s) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)|≤C:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  obtain ⟨S,hs,hS,A,hA,rfl⟩:=hB
  let n:=actualPalmMarkedTimeSize S
  let τ:=actualPalmMarkedTimeGrid S ⟨s,hs⟩
  have hτ:StrictMono τ:=(actualPalmMarkedTimeGrid S ⟨s,hs⟩).strictMono
  have hs':τ (Fin.last n)=s:=actualPalmMarkedTimeGridLast S s hs hS
  let ν:=asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ.monotone
  haveI:IsProbabilityMeasure ν:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp n τ hτ.monotone
  let K:=asepFiniteRangeMarkedMarkovKernel D p hp (d:ℝ) d.2
  let K':Kernel (Fin (n+1)→(ASEPFiniteRangeMarkedState D)) (ASEPFiniteRangeMarkedState D):=K.comap (fun h=>h (Fin.last n)) (measurable_pi_apply (Fin.last n))
  haveI:IsMarkovKernel K':=inferInstance
  let r:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(fun j=>asepFiniteRangeMarkedJointRegularization D a (τ j))
  let r0:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(fun j=>asepFiniteRangeMarkedPathState D a (τ j))
  let v:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(r a,asepFiniteRangeMarkedJointRegularization D a (s+d))
  let v0:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(r0 a,asepFiniteRangeMarkedPathState D a (s+d))
  let f':(Fin (n+1)→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)→ℝ:=
    (A×ˢuniv).indicator (fun z=>f (z.1 (Fin.last n),z.2))
  let g':(Fin (n+1)→(ASEPFiniteRangeMarkedState D))→ℝ:=A.indicator (fun h=>g (h (Fin.last n)))
  have hf':Measurable f':=(hf.comp (((measurable_pi_apply (Fin.last n)).comp measurable_fst).prodMk measurable_snd)).indicator (hA.prod MeasurableSet.univ)
  have hg':Measurable g':=(hg.comp (measurable_pi_apply (Fin.last n))).indicator hA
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
  have hr:Measurable r:=measurable_pi_lambda _ fun _=>asepFiniteRangeMarkedJointRegularizationMeasurable D _
  have hr0:Measurable r0:=measurable_pi_lambda _ fun _=>asepFiniteRangeMarkedPathStateMeasurable D _
  have hv:Measurable v:=hr.prodMk (asepFiniteRangeMarkedJointRegularizationMeasurable D _)
  have hv0:Measurable v0:=hr0.prodMk (asepFiniteRangeMarkedPathStateMeasurable D _)
  have hre:r=ᵐ[μ] r0:=by
    have HH:∀ᵐa∂μ,∀j,asepFiniteRangeMarkedJointRegularization D a (τ j)=asepFiniteRangeMarkedPathState D a (τ j):=by
      rw [ae_all_iff];exact fun j=>asepFiniteRangeMarkedJointModification D ρ hρ hρ1 p hp _
    filter_upwards [HH] with a ha
    exact funext ha
  have hve:v=ᵐ[μ] v0:=by
    filter_upwards [hre,asepFiniteRangeMarkedJointModification D ρ hρ hρ1 p hp (s+d)] with a ha hb
    exact Prod.ext ha hb
  have hr0law:Measure.map r0 μ=ν:=asepFiniteRangeMarkedRealTimeOrderedGrid D ρ hρ hρ1 p hp n τ hτ
  have hv0law:Measure.map v0 μ=ν.compProd K':=by
    have hlt:τ (Fin.last n)<s+d:=by rw [hs'];exact lt_add_of_pos_right _ hd
    have HH:=asepFiniteRangeMarkedRealTimeNextJoint D ρ hρ hρ1 p hp n τ hτ (s+d) hlt
    have ht0:((s+d:NNReal):ℝ)-(τ (Fin.last n):ℝ)=(d:ℝ):=by rw [hs',NNReal.coe_add];ring
    simp only [ht0] at HH
    exact HH
  have h1:(∫a in r ⁻¹' A,f (asepFiniteRangeMarkedJointRegularization D a s,asepFiniteRangeMarkedJointRegularization D a (s+d)) ∂μ)=∫z,f' z ∂ν.compProd K':=by
    rw [←integral_indicator (hA.preimage hr)]
    have hh:(r ⁻¹' A).indicator (fun a=>f (asepFiniteRangeMarkedJointRegularization D a s,asepFiniteRangeMarkedJointRegularization D a (s+d)))=(fun a=>f' (v a)):=by
      funext a
      by_cases h:r a∈A <;> simp [f',v,h,Set.indicator_of_mem,Set.indicator_of_notMem,r,hs']
    rw [hh]
    have hvE:(fun a=>f' (v a))=ᵐ[μ] (fun a=>f' (v0 a)):=hve.fun_comp f'
    rw [integral_congr_ae hvE,←integral_map hv0.aemeasurable hf'.stronglyMeasurable.aestronglyMeasurable,hv0law]
  have h2:(∫a in r ⁻¹' A,g (asepFiniteRangeMarkedJointRegularization D a s) ∂μ)=∫h,g' h ∂ν:=by
    rw [←integral_indicator (hA.preimage hr)]
    have hh:(r ⁻¹' A).indicator (fun a=>g (asepFiniteRangeMarkedJointRegularization D a s))=(fun a=>g' (r a)):=by
      funext a
      by_cases h:r a∈A <;> simp [g',h,Set.indicator_of_mem,Set.indicator_of_notMem,r,hs']
    have hrE:(fun a=>g' (r a))=ᵐ[μ] (fun a=>g' (r0 a)):=hre.fun_comp g'
    rw [hh,integral_congr_ae hrE,←integral_map hr0.aemeasurable hg'.stronglyMeasurable.aestronglyMeasurable,hr0law]
  change |(∫a in r ⁻¹' A,f (asepFiniteRangeMarkedJointRegularization D a s,asepFiniteRangeMarkedJointRegularization D a (s+d)) ∂μ)-
      (∫a in r ⁻¹' A,g (asepFiniteRangeMarkedJointRegularization D a s) ∂μ)|≤C
  rw [h1,h2]
  exact H

#print axioms asepFiniteRangeMarkedHistoryPairUniformError
end
end ASEPTwoPin
