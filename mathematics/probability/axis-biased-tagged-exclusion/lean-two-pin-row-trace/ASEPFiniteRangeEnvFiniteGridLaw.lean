import ASEPActualPalmFiniteTimeChain
import ASEPFiniteRangeMarkedEnvironmentKernel
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

def asepFiniteRangeEnvAppendLaw (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+1)→ActualPalmConfig)) (t:ℝ) (ht:0≤t):Measure (Fin (n+2)→ActualPalmConfig):=
  Measure.map (fun q:(Fin (n+1)→ActualPalmConfig)×ActualPalmConfig=>Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2)
      (μ.compProd ((asepFiniteRangeEnvironmentKernel D p hp t ht).comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)))

theorem asepFiniteRangeEnvAppendLawProbability (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+1)→ActualPalmConfig)) [IsProbabilityMeasure μ] (t:ℝ) (ht:0≤t):
    IsProbabilityMeasure (asepFiniteRangeEnvAppendLaw D ρ hρ hρ1 p hp n μ t ht):=by
  let K:Kernel (Fin (n+1)→ActualPalmConfig) ActualPalmConfig:=(asepFiniteRangeEnvironmentKernel D p hp t ht).comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
  haveI:IsMarkovKernel K:=inferInstance
  haveI:IsProbabilityMeasure (μ.compProd K):=inferInstance
  constructor
  rw [asepFiniteRangeEnvAppendLaw,Measure.map_apply (actualPalmFinSnocMeasurable (n+1)) MeasurableSet.univ,Set.preimage_univ]
  exact measure_univ

theorem asepFiniteRangeEnvAppendLawPrefix (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+1)→ActualPalmConfig)) [IsProbabilityMeasure μ] (t:ℝ) (ht:0≤t):
    Measure.map (fun h:Fin (n+2)→ActualPalmConfig=>Fin.init h) (asepFiniteRangeEnvAppendLaw D ρ hρ hρ1 p hp n μ t ht)=μ:=by
  let K:Kernel (Fin (n+1)→ActualPalmConfig) ActualPalmConfig:=(asepFiniteRangeEnvironmentKernel D p hp t ht).comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
  haveI:IsMarkovKernel K:=inferInstance
  rw [asepFiniteRangeEnvAppendLaw,Measure.map_map (measurable_pi_lambda (fun h:Fin (n+2)→ActualPalmConfig=>Fin.init h) fun i=>measurable_pi_apply i.castSucc) (actualPalmFinSnocMeasurable (n+1))]
  change Measure.map (fun q:(Fin (n+1)→ActualPalmConfig)×ActualPalmConfig=>Fin.init (Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2)) (μ.compProd K)=μ
  simp_rw [Fin.init_snoc]
  exact Measure.fst_compProd μ K

def asepFiniteRangeEnvFiniteGridLaw (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i):
    (n:ℕ)→(τ:Fin (n+1)→ℝ)→Monotone τ→Measure (Fin (n+1)→ActualPalmConfig)
  | 0, _, _=>Measure.map (fun η _=>η) (actualPalmBernoulliMeasure ρ hρ hρ1)
  | n+1, τ, hτ=>asepFiniteRangeEnvAppendLaw D ρ hρ hρ1 p hp n
      (asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 p hp n (Fin.init τ) (fun i j h=>hτ h))
      (τ (Fin.last (n+1))-τ ((Fin.last n).castSucc))
      (sub_nonneg.mpr (hτ (Fin.le_last _)))

theorem asepFiniteRangeEnvFiniteGridProbability (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→ℝ) (hτ:Monotone τ):IsProbabilityMeasure (asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ):=by
  induction n with
  | zero=>
    haveI:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
    constructor
    rw [asepFiniteRangeEnvFiniteGridLaw,Measure.map_apply (measurable_pi_lambda (fun η:ActualPalmConfig=>fun _:Fin 1=>η) fun _=>measurable_id) MeasurableSet.univ,Set.preimage_univ,measure_univ]
  | succ n ih=>
    rw [asepFiniteRangeEnvFiniteGridLaw]
    haveI:=ih (Fin.init τ) (fun i j h=>hτ h)
    exact asepFiniteRangeEnvAppendLawProbability D ρ hρ hρ1 p hp _ _ _ _

theorem asepFiniteRangeEnvFiniteGridPrefix (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+2)→ℝ) (hτ:Monotone τ):
    Measure.map (fun h:Fin (n+2)→ActualPalmConfig=>Fin.init h) (asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 p hp (n+1) τ hτ)=
      asepFiniteRangeEnvFiniteGridLaw D ρ hρ hρ1 p hp n (Fin.init τ) (fun i j h=>hτ h):=by
  rw [asepFiniteRangeEnvFiniteGridLaw]
  haveI:=asepFiniteRangeEnvFiniteGridProbability D ρ hρ hρ1 p hp n (Fin.init τ) (fun i j h=>hτ h)
  exact asepFiniteRangeEnvAppendLawPrefix D ρ hρ hρ1 p hp _ _ _ _

#print axioms asepFiniteRangeEnvAppendLawProbability
#print axioms asepFiniteRangeEnvAppendLawPrefix
#print axioms asepFiniteRangeEnvFiniteGridProbability
#print axioms asepFiniteRangeEnvFiniteGridPrefix
end
end ASEPTwoPin
