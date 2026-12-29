import ASEPFiniteRangeHilbertMeanErgodic
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeEnvironmentKernel (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t):Kernel ActualPalmConfig ActualPalmConfig:=
  ⟨asepFiniteRangeEnvironmentTransition D p hp t ht,asepFiniteRangeEnvironmentTransitionMeasurable D p hp t ht⟩

instance asepFiniteRangeEnvironmentKernelMarkov (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t):IsMarkovKernel (asepFiniteRangeEnvironmentKernel D p hp t ht) where
  isProbabilityMeasure η:=asepFiniteRangeEnvironmentTransitionProbability D p hp t ht η

theorem asepFiniteRangeMarkedEnvRegularizedStationary (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site)
    (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (s:NNReal):
    Measure.map (fun a:ASEPFiniteRangeMarkedRealTimePath D=>asepFiniteRangeMarkedEnvRegularization D a s)
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=actualPalmBernoulliMeasure ρ hρ hρ1:=by
  rw [show Measure.map (fun a:ASEPFiniteRangeMarkedRealTimePath D=>asepFiniteRangeMarkedEnvRegularization D a s)
        (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      Measure.map (fun a:ASEPFiniteRangeMarkedRealTimePath D=>(asepFiniteRangeMarkedPathState D a s).1)
        (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) from Measure.map_congr (asepFiniteRangeMarkedEnvModification D ρ hρ hρ1 p hp s)]
  change Measure.map (Prod.fst∘fun a:ASEPFiniteRangeMarkedRealTimePath D=>asepFiniteRangeMarkedPathState D a s) _=_
  rw [←Measure.map_map measurable_fst (asepFiniteRangeMarkedPathStateMeasurable D s),asepFiniteRangeMarkedRealTimeStateMarginal,
      asepFiniteRangeMarkedInitialStationary ρ hρ hρ1 D hD p hp]

theorem asepFiniteRangeMarkedEnvRegularizedPairLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site)
    (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (s t:NNReal) (hst:s<t):
    Measure.map (fun a:ASEPFiniteRangeMarkedRealTimePath D=>(asepFiniteRangeMarkedEnvRegularization D a s,asepFiniteRangeMarkedEnvRegularization D a t))
      (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
    (actualPalmBernoulliMeasure ρ hρ hρ1).compProd (asepFiniteRangeEnvironmentKernel D p hp ((t:ℝ)-(s:ℝ)) (sub_nonneg.mpr (by exact_mod_cast hst.le))):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let ν:=actualPalmBernoulliMeasure ρ hρ hρ1
  let d:ℝ:=(t:ℝ)-(s:ℝ)
  have hd:0≤d:=sub_nonneg.mpr (by exact_mod_cast hst.le)
  let K:=asepFiniteRangeEnvironmentKernel D p hp d hd
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure ν:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  let f:=fun a:ASEPFiniteRangeMarkedRealTimePath D=>(asepFiniteRangeMarkedEnvRegularization D a s,asepFiniteRangeMarkedEnvRegularization D a t)
  have hf:Measurable f:=(asepFiniteRangeMarkedEnvRegularizationMeasurable D s).prodMk (asepFiniteRangeMarkedEnvRegularizationMeasurable D t)
  haveI:IsProbabilityMeasure (Measure.map f μ):=⟨by rw [Measure.map_apply hf MeasurableSet.univ,preimage_univ,measure_univ]⟩
  change Measure.map f μ=ν.compProd K
  apply Measure.ext_prod
  intro A B hA hB
  have he:Measure.map f μ=Measure.map (fun a:ASEPFiniteRangeMarkedRealTimePath D=>((asepFiniteRangeMarkedPathState D a s).1,(asepFiniteRangeMarkedPathState D a t).1)) μ:=by
    apply Measure.map_congr
    filter_upwards [asepFiniteRangeMarkedEnvModification D ρ hρ hρ1 p hp s,asepFiniteRangeMarkedEnvModification D ρ hρ hρ1 p hp t] with a hs ht
    exact Prod.ext hs ht
  have hm0:Measurable (fun a:ASEPFiniteRangeMarkedRealTimePath D=>((asepFiniteRangeMarkedPathState D a s).1,(asepFiniteRangeMarkedPathState D a t).1)):=(measurable_fst.comp (asepFiniteRangeMarkedPathStateMeasurable D s)).prodMk (measurable_fst.comp (asepFiniteRangeMarkedPathStateMeasurable D t))
  rw [he,Measure.map_apply hm0 (hA.prod hB),Measure.compProd_apply_prod hA hB]
  let τ:Fin 1→NNReal:=fun _=>s
  have hτ:StrictMono τ:=fun a b hab=>False.elim ((not_lt_of_ge (le_of_eq (Subsingleton.elim b a))) hab)
  let A':Set (Fin 1→ASEPFiniteRangeMarkedState D):=(fun h=>(h 0).1) ⁻¹' A
  let B':Set (ASEPFiniteRangeMarkedState D):=Prod.fst ⁻¹' B
  have hA':MeasurableSet A':=hA.preimage (measurable_fst.comp (measurable_pi_apply 0))
  have hB':MeasurableSet B':=hB.preimage measurable_fst
  have H:=asepFiniteRangeMarkedRealTimeMarkovEvents D ρ hρ hρ1 p hp 0 τ hτ t hst A' hA' B' hB'
  change μ ((fun a:ASEPFiniteRangeMarkedRealTimePath D=>((asepFiniteRangeMarkedPathState D a s).1,(asepFiniteRangeMarkedPathState D a t).1)) ⁻¹' (A×ˢB))=
    ∫⁻η in A,K η B ∂ν
  rw [show (fun a:ASEPFiniteRangeMarkedRealTimePath D=>((asepFiniteRangeMarkedPathState D a s).1,(asepFiniteRangeMarkedPathState D a t).1)) ⁻¹' (A×ˢB)=
      ((fun a:ASEPFiniteRangeMarkedRealTimePath D=>fun j=>asepFiniteRangeMarkedPathState D a (τ j)) ⁻¹' A')∩((fun a:ASEPFiniteRangeMarkedRealTimePath D=>asepFiniteRangeMarkedPathState D a t) ⁻¹' B') from rfl,H]
  have he':∀u:ASEPFiniteRangeMarkedState D,asepFiniteRangeMarkedTransitionMeasure D p hp d hd u B'=K u.1 B:=by
    intro u
    change _=asepFiniteRangeEnvironmentTransition D p hp d hd u.1 B
    rw [←Measure.map_apply measurable_fst hB,asepFiniteRangeMarkedEnvironmentTransitionExact ρ hρ hρ1 D p hp d hd]
  change (∫⁻h in A',asepFiniteRangeMarkedTransitionMeasure D p hp d hd (h 0) B' ∂asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp 0 τ hτ.monotone)=_
  simp_rw [he']
  rw [asepFiniteRangeMarkedFiniteGridLaw]
  let η0:=asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp s s.2
  let g:=fun u:ASEPFiniteRangeMarkedState D=>fun _:Fin 1=>u
  have hg:Measurable g:=measurable_pi_lambda _ fun _=>measurable_id
  have hm:Measurable (fun h:Fin 1→ASEPFiniteRangeMarkedState D=>K (h 0).1 B):=(Measure.measurable_coe hB).comp ((asepFiniteRangeEnvironmentTransitionMeasurable D p hp d hd).comp (measurable_fst.comp (measurable_pi_apply 0)))
  change (∫⁻h in A',K (h 0).1 B ∂Measure.map g η0)=_
  rw [setLIntegral_map hA' hm hg]
  change (∫⁻u in Prod.fst ⁻¹' A,K u.1 B ∂η0)=_
  have hk : Measurable (fun η : ActualPalmConfig => K η B) :=
    (Measure.measurable_coe hB).comp (asepFiniteRangeEnvironmentTransitionMeasurable D p hp d hd)
  have hmap : Measure.map (Prod.fst : ASEPFiniteRangeMarkedState D → ActualPalmConfig) η0 = ν :=
    asepFiniteRangeMarkedInitialStationary ρ hρ hρ1 D hD p hp s s.2
  calc
    _ = ∫⁻ η in A, K η B ∂Measure.map (Prod.fst : ASEPFiniteRangeMarkedState D → ActualPalmConfig) η0 :=
      (setLIntegral_map hA hk measurable_fst).symm
    _ = _ := by rw [hmap]

#print axioms asepFiniteRangeEnvironmentKernelMarkov
#print axioms asepFiniteRangeMarkedEnvRegularizedStationary
#print axioms asepFiniteRangeMarkedEnvRegularizedPairLaw
end
end ASEPTwoPin
