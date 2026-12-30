import ASEP1DRankStepAbsoluteBound
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedHistoryPairNonnegativeBound (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (s d:NNReal) (hd:0<d)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hB:B∈asepFiniteRangeMarkedPastEvents D s)
    (f:(ASEPFiniteRangeMarkedState D)×(ASEPFiniteRangeMarkedState D)→ℝ) (g:(ASEPFiniteRangeMarkedState D)→ℝ)
    (hf:Measurable f) (hg:Measurable g) (U:ℝ)
    (hfU:∀z,0≤f z ∧ f z≤U) (hgU:∀z,0≤g z ∧ g z≤U)
    (herror:∀u,(∫z,f (u,z) ∂asepFiniteRangeMarkedMarkovKernel D p hp (d:ℝ) d.2 u)≤g u):
    (∫a in B,f (asepFiniteRangeMarkedJointRegularization D a s,asepFiniteRangeMarkedJointRegularization D a (s+d))
        ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤
      (∫a in B,g (asepFiniteRangeMarkedJointRegularization D a s) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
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
  have hU:0≤U:=(hfU (default,default)).1.trans (hfU (default,default)).2
  have hfB:∀z,0≤f' z ∧ f' z≤U:=by intro z;unfold f';by_cases h:z.1∈A <;> simp [h,hfU,hU]
  have hgB:∀z,0≤g' z ∧ g' z≤U:=by intro z;unfold g';by_cases h:z∈A <;> simp [h,hgU,hU]
  have he:∀h,(∫z,f' (h,z) ∂K' h)≤g' h:=by
    intro h
    by_cases hh:h∈A
    · have hf0:(fun z=>f' (h,z))=fun z=>f (h (Fin.last n),z):=funext fun z=>by simp [f',hh]
      rw [hf0]
      simpa [g',hh,K',Kernel.comap_apply] using herror (h (Fin.last n))
    · have hf0:(fun z=>f' (h,z))=fun _=>0:=funext fun z=>by simp [f',hh]
      rw [hf0]
      simp [g',hh]
  have IF:Integrable f' (ν.compProd K'):=Integrable.of_bound hf'.stronglyMeasurable.aestronglyMeasurable U (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (hfB z).1];exact (hfB z).2)
  have IG:Integrable g' ν:=Integrable.of_bound hg'.stronglyMeasurable.aestronglyMeasurable U (Eventually.of_forall fun a=>by rw [Real.norm_eq_abs,abs_of_nonneg (hgB a).1];exact (hgB a).2)
  have H0:ENNReal.ofReal (∫z,f' z ∂ν.compProd K')≤ENNReal.ofReal (∫h,g' h ∂ν):=by
    rw [ofReal_integral_eq_lintegral_ofReal IF (Eventually.of_forall fun z=>(hfB z).1),ofReal_integral_eq_lintegral_ofReal IG (Eventually.of_forall fun z=>(hgB z).1),Measure.lintegral_compProd (μ:=ν) (κ:=K') (show Measurable (fun z=>ENNReal.ofReal (f' z)) from ENNReal.measurable_ofReal.comp hf')]
    apply lintegral_mono
    intro a
    haveI:IsProbabilityMeasure (K' a):=inferInstance
    have hi:Integrable (fun b=>f' (a,b)) (K' a):=Integrable.of_bound
      (hf'.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable U
      (Eventually.of_forall fun b=>by rw [Real.norm_eq_abs,abs_of_nonneg (hfB (a,b)).1];exact (hfB (a,b)).2)
    change (∫⁻b,ENNReal.ofReal (f' (a,b)) ∂K' a)≤ENNReal.ofReal (g' a)
    rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun b=>(hfB (a,b)).1)]
    exact ENNReal.ofReal_le_ofReal (he a)
  have H:(∫z,f' z ∂ν.compProd K')≤∫h,g' h ∂ν:=by
    simpa only [ENNReal.toReal_ofReal (integral_nonneg fun z=>(hfB z).1),ENNReal.toReal_ofReal (integral_nonneg fun z=>(hgB z).1)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top H0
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
  change (∫a in r ⁻¹' A,f (asepFiniteRangeMarkedJointRegularization D a s,asepFiniteRangeMarkedJointRegularization D a (s+d)) ∂μ)≤
      (∫a in r ⁻¹' A,g (asepFiniteRangeMarkedJointRegularization D a s) ∂μ)
  rw [h1,h2]
  exact H

#print axioms asepFiniteRangeMarkedHistoryPairNonnegativeBound
end
end ASEPTwoPin
