import ASEPActualPalmMarkedInitialPathLaw
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedInitialEnvironment (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t):
    Measure.map Prod.fst (actualPalmMarkedInitialAt ρ hρ hρ1 p hp t ht)=actualPalmBernoulliMeasure ρ hρ hρ1:=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  let f:ActualPalmConfig→ActualPalmMarkedState:=fun η=>(η,fun _=>0)
  have hf:Measurable f:=measurable_id.prodMk measurable_const
  ext A hA
  rw [Measure.map_apply measurable_fst hA,actualPalmMarkedInitialAt,Measure.bind_apply (hA.preimage measurable_fst) (actualPalmMarkedTransitionMeasureMeasurable p hp t ht).aemeasurable]
  unfold actualPalmMarkedInitialMeasure
  change (∫⁻u,actualPalmMarkedTransitionMeasure p hp t ht u (Prod.fst ⁻¹' A) ∂Measure.map f μ)=μ A
  rw [lintegral_congr (fun u=>by rw [←Measure.map_apply measurable_fst hA,actualPalmMarkedTransitionEnvironment ρ hρ hρ1 p hp t ht u])]
  have hg:Measurable (fun u:ActualPalmMarkedState=>actualPalmTransitionMeasure ρ hρ hρ1 p hp t ht u.1 A):=(Measure.measurable_coe hA).comp ((actualPalmTransitionMeasureMeasurable ρ hρ hρ1 p hp t ht).comp measurable_fst)
  rw [lintegral_map hg hf]
  change (∫⁻η,actualPalmTransitionMeasure ρ hρ hρ1 p hp t ht η A ∂μ)=μ A
  rw [←Measure.bind_apply hA (actualPalmTransitionMeasureMeasurable ρ hρ hρ1 p hp t ht).aemeasurable,actualPalmTransitionStationaryBernoulli]

def actualPalmMarkedGridEnv (n:ℕ) (a:Fin (n+1)→ActualPalmMarkedState):Fin (n+1)→ActualPalmConfig:=fun i=>(a i).1

theorem actualPalmMarkedGridEnvMeasurable (n:ℕ):Measurable (actualPalmMarkedGridEnv n):=
  measurable_pi_lambda _ fun i=>measurable_fst.comp (measurable_pi_apply i)

theorem actualPalmMarkedAppendEnvironment (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+1)→ActualPalmMarkedState)) [IsProbabilityMeasure μ] (t:ℝ) (ht:0≤t):
    Measure.map (actualPalmMarkedGridEnv (n+1)) (actualPalmMarkedAppendLaw ρ hρ hρ1 p hp n μ t ht)=
      actualPalmAppendLaw ρ hρ hρ1 p hp n (Measure.map (actualPalmMarkedGridEnv n) μ) t ht:=by
  let F:=actualPalmMarkedGridEnv n
  let K:= (actualPalmMarkedMarkovKernel p hp t ht).comap (fun h:Fin (n+1)→ActualPalmMarkedState=>h (Fin.last n)) (measurable_pi_apply _)
  let L:= (actualPalmMarkovKernel ρ hρ hρ1 p hp t ht).comap (fun h:Fin (n+1)→ActualPalmConfig=>h (Fin.last n)) (measurable_pi_apply _)
  let h:=fun q:(Fin (n+1)→ActualPalmMarkedState)×ActualPalmMarkedState=>(F q.1,q.2.1)
  have hh:Measurable h:=((actualPalmMarkedGridEnvMeasurable n).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  haveI:IsProbabilityMeasure (Measure.map F μ):=⟨by rw [Measure.map_apply (actualPalmMarkedGridEnvMeasurable n) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have H:Measure.map h (μ.compProd K)=(Measure.map F μ).compProd L:=by
    ext A hA
    rw [Measure.map_apply hh hA,Measure.compProd_apply (hA.preimage hh),Measure.compProd_apply hA]
    let g:=fun a':Fin (n+1)→ActualPalmConfig=>(L a') (Prod.mk a' ⁻¹' A)
    have hg:Measurable g:=Kernel.measurable_kernel_prodMk_left (κ:=L) hA
    rw [lintegral_map hg (actualPalmMarkedGridEnvMeasurable n)]
    apply lintegral_congr
    intro a
    unfold g K L
    simp_rw [Kernel.comap_apply]
    have HE:Prod.mk a ⁻¹' (h ⁻¹' A)=Prod.fst ⁻¹' (Prod.mk (F a) ⁻¹' A):=rfl
    rw [HE,←Measure.map_apply measurable_fst (hA.preimage measurable_prodMk_left)]
    exact congrArg (fun μ:Measure ActualPalmConfig=>μ (Prod.mk (F a) ⁻¹' A)) (actualPalmMarkedTransitionEnvironment ρ hρ hρ1 p hp t ht (a (Fin.last n)))
  unfold actualPalmMarkedAppendLaw actualPalmAppendLaw
  rw [Measure.map_map (actualPalmMarkedGridEnvMeasurable _) (actualPalmMarkedFinSnocMeasurable _)]
  have he:actualPalmMarkedGridEnv (n+1)∘(fun q:(Fin (n+1)→ActualPalmMarkedState)×ActualPalmMarkedState=>Fin.snoc (α:=fun _=>ActualPalmMarkedState) q.1 q.2)=
      (fun q:(Fin (n+1)→ActualPalmConfig)×ActualPalmConfig=>Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2)∘h:=by
    funext q i
    induction i using Fin.lastCases
    · simp [actualPalmMarkedGridEnv,h]
    · rename_i j
      simp [actualPalmMarkedGridEnv,h,F]
  rw [he,←Measure.map_map (actualPalmFinSnocMeasurable _) hh,H]

theorem actualPalmMarkedGridEnvironment (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:Monotone τ):
    Measure.map (actualPalmMarkedGridEnv n) (actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ)=
      actualPalmFiniteGridLaw ρ hρ hρ1 p hp n (fun i=>(τ i:ℝ)) (fun i j h=>by exact_mod_cast hτ h):=by
  induction n with
  | zero=>
    have hm:Measurable (fun u:ActualPalmMarkedState=>fun _:Fin 1=>u):=measurable_pi_lambda _ fun _=>measurable_id
    have hme:Measurable (fun η:ActualPalmConfig=>fun _:Fin 1=>η):=measurable_pi_lambda _ fun _=>measurable_id
    rw [actualPalmMarkedFiniteGridLaw,actualPalmFiniteGridLaw,Measure.map_map (actualPalmMarkedGridEnvMeasurable _) hm]
    have he:actualPalmMarkedGridEnv 0 ∘ (fun u:ActualPalmMarkedState=>fun _:Fin 1=>u)=
        (fun η:ActualPalmConfig=>fun _:Fin 1=>η)∘Prod.fst:=rfl
    rw [he,←Measure.map_map hme measurable_fst,actualPalmMarkedInitialEnvironment]
  | succ n ih=>
    rw [actualPalmMarkedFiniteGridLaw,actualPalmFiniteGridLaw]
    haveI:=actualPalmMarkedFiniteGridProbability ρ hρ hρ1 p hp n (Fin.init τ) (fun i j h=>hτ h)
    rw [actualPalmMarkedAppendEnvironment,ih]
    rfl

#print axioms actualPalmMarkedInitialEnvironment
#print axioms actualPalmMarkedGridEnvMeasurable
#print axioms actualPalmMarkedAppendEnvironment
#print axioms actualPalmMarkedGridEnvironment
end
end ASEPTwoPin
