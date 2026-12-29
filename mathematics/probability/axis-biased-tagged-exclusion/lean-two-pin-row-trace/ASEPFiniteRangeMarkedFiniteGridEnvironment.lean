import ASEPFiniteRangeEnvFiniteGridLaw
import ASEPFiniteRangeMarkedFiniteGridLaw
import ASEPFiniteRangeMarkedInitialStationary
import ASEPFiniteRangeMarkedEnvironmentTransition
open scoped NNReal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedGridEnv (D:Finset Site) (n:ℕ) (a:Fin (n+1)→(ASEPFiniteRangeMarkedState D)):Fin (n+1)→ActualPalmConfig:=fun i=>(a i).1

theorem asepFiniteRangeMarkedGridEnvMeasurable (D:Finset Site) (n:ℕ):Measurable (asepFiniteRangeMarkedGridEnv D n):=
  measurable_pi_lambda _ fun i=>measurable_fst.comp (measurable_pi_apply i)

theorem asepFiniteRangeMarkedAppendEnvironment (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+1)→(ASEPFiniteRangeMarkedState D))) [IsProbabilityMeasure μ] (t:ℝ) (ht:0≤t):
    Measure.map (asepFiniteRangeMarkedGridEnv D (n+1)) (asepFiniteRangeMarkedAppendLaw D ρ hρ hρ1 p hp n μ t ht)=
      asepFiniteRangeEnvAppendLaw D ρ hρ hρ1 p hp n (Measure.map (asepFiniteRangeMarkedGridEnv D n) μ) t ht:=by
  let F:=asepFiniteRangeMarkedGridEnv D n
  let K:= (asepFiniteRangeMarkedMarkovKernel D p hp t ht).comap (fun h:Fin (n+1)→(ASEPFiniteRangeMarkedState D)=>h (Fin.last n)) (measurable_pi_apply _)
  let L:= (asepFiniteRangeEnvironmentKernel D p hp t ht).comap (fun h:Fin (n+1)→ActualPalmConfig=>h (Fin.last n)) (measurable_pi_apply _)
  let h:=fun q:(Fin (n+1)→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>(F q.1,q.2.1)
  have hh:Measurable h:=((asepFiniteRangeMarkedGridEnvMeasurable D n).comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  haveI:IsProbabilityMeasure (Measure.map F μ):=⟨by rw [Measure.map_apply (asepFiniteRangeMarkedGridEnvMeasurable D n) MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  have H:Measure.map h (μ.compProd K)=(Measure.map F μ).compProd L:=by
    ext A hA
    rw [Measure.map_apply hh hA,Measure.compProd_apply (hA.preimage hh),Measure.compProd_apply hA]
    let g:=fun a':Fin (n+1)→ActualPalmConfig=>(L a') (Prod.mk a' ⁻¹' A)
    have hg:Measurable g:=Kernel.measurable_kernel_prodMk_left (κ:=L) hA
    rw [lintegral_map hg (asepFiniteRangeMarkedGridEnvMeasurable D n)]
    apply lintegral_congr
    intro a
    unfold g K L
    simp_rw [Kernel.comap_apply]
    have HE:Prod.mk a ⁻¹' (h ⁻¹' A)=Prod.fst ⁻¹' (Prod.mk (F a) ⁻¹' A):=rfl
    rw [HE,←Measure.map_apply measurable_fst (hA.preimage measurable_prodMk_left)]
    exact congrArg (fun μ:Measure ActualPalmConfig=>μ (Prod.mk (F a) ⁻¹' A)) (asepFiniteRangeMarkedEnvironmentTransitionExact ρ hρ hρ1 D p hp t ht (a (Fin.last n)))
  unfold asepFiniteRangeMarkedAppendLaw asepFiniteRangeEnvAppendLaw
  rw [Measure.map_map (asepFiniteRangeMarkedGridEnvMeasurable D _) (asepFiniteRangeMarkedFinSnocMeasurable D _)]
  have he:asepFiniteRangeMarkedGridEnv D (n+1)∘(fun q:(Fin (n+1)→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2)=
      (fun q:(Fin (n+1)→ActualPalmConfig)×ActualPalmConfig=>Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2)∘h:=by
    funext q i
    induction i using Fin.lastCases
    · simp [asepFiniteRangeMarkedGridEnv,h]
    · rename_i j
      simp [asepFiniteRangeMarkedGridEnv,h,F]
  rw [he,←Measure.map_map (actualPalmFinSnocMeasurable _) hh,H]

theorem asepFiniteRangeMarkedGridEnvironment (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→NNReal) (hτ:Monotone τ):
    Measure.map (asepFiniteRangeMarkedGridEnv D n) (asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ)=
      asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 p hp n (fun i=>(τ i:ℝ)) (fun i j h=>by exact_mod_cast hτ h):=by
  induction n with
  | zero=>
    have hm:Measurable (fun u:(ASEPFiniteRangeMarkedState D)=>fun _:Fin 1=>u):=measurable_pi_lambda _ fun _=>measurable_id
    have hme:Measurable (fun η:ActualPalmConfig=>fun _:Fin 1=>η):=measurable_pi_lambda _ fun _=>measurable_id
    rw [asepFiniteRangeMarkedFiniteGridLaw,asepFiniteRangeEnvFiniteGridLaw,Measure.map_map (asepFiniteRangeMarkedGridEnvMeasurable D _) hm]
    have he:asepFiniteRangeMarkedGridEnv D 0 ∘ (fun u:(ASEPFiniteRangeMarkedState D)=>fun _:Fin 1=>u)=
        (fun η:ActualPalmConfig=>fun _:Fin 1=>η)∘Prod.fst:=rfl
    rw [he,←Measure.map_map hme measurable_fst,asepFiniteRangeMarkedInitialStationary ρ hρ hρ1 D hD p hp _ _]
  | succ n ih=>
    rw [asepFiniteRangeMarkedFiniteGridLaw,asepFiniteRangeEnvFiniteGridLaw]
    haveI:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp n (Fin.init τ) (fun i j h=>hτ h)
    rw [asepFiniteRangeMarkedAppendEnvironment,ih]
    rfl

#print axioms asepFiniteRangeMarkedGridEnvMeasurable
#print axioms asepFiniteRangeMarkedAppendEnvironment
#print axioms asepFiniteRangeMarkedGridEnvironment
end
end ASEPTwoPin
