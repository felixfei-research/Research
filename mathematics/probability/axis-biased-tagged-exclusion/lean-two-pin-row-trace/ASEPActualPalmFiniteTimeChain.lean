import ASEPActualPalmTransitionChapmanKolmogorov
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

abbrev ActualPalmConfig:=Site→Bool

def actualPalmMarkovKernel (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t):
    Kernel ActualPalmConfig ActualPalmConfig:=
  ⟨actualPalmTransitionMeasure ρ hρ hρ1 p hp t ht,actualPalmTransitionMeasureMeasurable ρ hρ hρ1 p hp t ht⟩

instance actualPalmMarkovKernelIsMarkov (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t):
    IsMarkovKernel (actualPalmMarkovKernel ρ hρ hρ1 p hp t ht):=
  ⟨fun η=>actualPalmTransitionMeasureProbability ρ hρ hρ1 p hp t ht η⟩

theorem actualPalmMarkovKernelComp (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t u:ℝ) (ht:0≤t) (hu:0≤u):
    (actualPalmMarkovKernel ρ hρ hρ1 p hp u hu).comp (actualPalmMarkovKernel ρ hρ hρ1 p hp t ht)=
      actualPalmMarkovKernel ρ hρ hρ1 p hp (t+u) (add_nonneg ht hu):=by
  apply Kernel.ext
  intro η
  rw [Kernel.comp_apply]
  exact actualPalmTransitionChapmanKolmogorov ρ hρ hρ1 p hp t u ht hu η

theorem actualPalmFinSnocMeasurable (n:ℕ):
    Measurable (fun q:(Fin n→ActualPalmConfig)×ActualPalmConfig=>Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2):=by
  apply measurable_pi_lambda
  intro i
  induction i using Fin.lastCases
  · simpa only [Fin.snoc_last] using (measurable_snd:Measurable (Prod.snd:((Fin n→ActualPalmConfig)×ActualPalmConfig)→ActualPalmConfig))
  · rename_i j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

def actualPalmFiniteChainLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i):(n:ℕ)→Measure (Fin (n+1)→ActualPalmConfig)
  | 0=>Measure.map (fun η _=>η) (actualPalmBernoulliMeasure ρ hρ hρ1)
  | n+1=>Measure.map (fun q:(Fin (n+1)→ActualPalmConfig)×ActualPalmConfig=>Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2)
      ((actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n).compProd
        ((actualPalmMarkovKernel ρ hρ hρ1 p hp (dt n) (hdt n)).comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)))

theorem actualPalmFiniteChainProbability (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i) (n:ℕ):
    IsProbabilityMeasure (actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n):=by
  induction n with
  | zero=>
    haveI:IsProbabilityMeasure (actualPalmBernoulliMeasure ρ hρ hρ1):=actualPalmBernoulliMeasureProbability ρ hρ hρ1
    constructor
    rw [actualPalmFiniteChainLaw,Measure.map_apply (measurable_pi_lambda (fun η:ActualPalmConfig=>(fun _:Fin 1=>η)) fun _=>measurable_id) MeasurableSet.univ,Set.preimage_univ,measure_univ]
  | succ n ih=>
    haveI:=ih
    let K:Kernel (Fin (n+1)→ActualPalmConfig) ActualPalmConfig:=(actualPalmMarkovKernel ρ hρ hρ1 p hp (dt n) (hdt n)).comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
    haveI:IsMarkovKernel K:=inferInstance
    haveI:IsProbabilityMeasure ((actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n).compProd K):=inferInstance
    constructor
    rw [actualPalmFiniteChainLaw,Measure.map_apply (actualPalmFinSnocMeasurable (n+1)) MeasurableSet.univ,Set.preimage_univ]
    exact measure_univ

theorem actualPalmFiniteChainPrefix (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i) (n:ℕ):
    Measure.map (fun h:Fin (n+2)→ActualPalmConfig=>Fin.init h)
      (actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt (n+1))=
      actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n:=by
  let μ:=actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n
  haveI:IsProbabilityMeasure μ:=actualPalmFiniteChainProbability ρ hρ hρ1 p hp dt hdt n
  let K:Kernel (Fin (n+1)→ActualPalmConfig) ActualPalmConfig:=(actualPalmMarkovKernel ρ hρ hρ1 p hp (dt n) (hdt n)).comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
  haveI:IsMarkovKernel K:=inferInstance
  rw [actualPalmFiniteChainLaw,Measure.map_map (measurable_pi_lambda (fun h:Fin (n+2)→ActualPalmConfig=>Fin.init h) fun i=>measurable_pi_apply i.castSucc) (actualPalmFinSnocMeasurable (n+1))]
  change Measure.map (fun q:(Fin (n+1)→ActualPalmConfig)×ActualPalmConfig=>Fin.init (Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2)) (μ.compProd K)=μ
  simp_rw [Fin.init_snoc]
  exact Measure.fst_compProd μ K

theorem actualPalmFiniteChainLatest (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (dt:ℕ→ℝ) (hdt:∀i,0≤dt i) (n:ℕ):
    Measure.map (fun h:Fin (n+1)→ActualPalmConfig=>h (Fin.last n))
      (actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n)=actualPalmBernoulliMeasure ρ hρ hρ1:=by
  induction n with
  | zero=>rw [actualPalmFiniteChainLaw,Measure.map_map (measurable_pi_apply _) (measurable_pi_lambda (fun η:ActualPalmConfig=>(fun _:Fin 1=>η)) fun _=>measurable_id)];exact Measure.map_id
  | succ n ih=>
    let μ:=actualPalmFiniteChainLaw ρ hρ hρ1 p hp dt hdt n
    haveI:IsProbabilityMeasure μ:=actualPalmFiniteChainProbability ρ hρ hρ1 p hp dt hdt n
    let K:=actualPalmMarkovKernel ρ hρ hρ1 p hp (dt n) (hdt n)
    let K':Kernel (Fin (n+1)→ActualPalmConfig) ActualPalmConfig:=K.comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
    haveI:IsMarkovKernel K':=inferInstance
    rw [actualPalmFiniteChainLaw,Measure.map_map (measurable_pi_apply _) (actualPalmFinSnocMeasurable (n+1))]
    change Measure.map (fun q:(Fin (n+1)→ActualPalmConfig)×ActualPalmConfig=>Fin.snoc (α:=fun _=>ActualPalmConfig) q.1 q.2 (Fin.last (n+1))) (μ.compProd K')=_
    simp_rw [Fin.snoc_last]
    ext s hs
    rw [Measure.map_apply measurable_snd hs,Measure.compProd_apply (measurable_snd hs)]
    have he:∀h:Fin (n+1)→ActualPalmConfig,Prod.mk h ⁻¹' (Prod.snd ⁻¹' s)=s:=fun h=>rfl
    change (∫⁻h,(K' h) (Prod.mk h ⁻¹' (Prod.snd ⁻¹' s)) ∂μ)=_
    simp_rw [he]
    unfold K'
    simp_rw [Kernel.comap_apply]
    have hK:Measurable (fun η=>K η s):=K.measurable_coe hs
    rw [←lintegral_map hK (measurable_pi_apply (Fin.last n)),ih]
    rw [←Measure.bind_apply hs K.measurable.aemeasurable]
    exact congrArg (fun m:Measure ActualPalmConfig=>m s) (actualPalmTransitionStationaryBernoulli ρ hρ hρ1 p hp (dt n) (hdt n))

#print axioms actualPalmMarkovKernelComp
#print axioms actualPalmFinSnocMeasurable
#print axioms actualPalmFiniteChainProbability
#print axioms actualPalmFiniteChainPrefix
#print axioms actualPalmFiniteChainLatest
end
end ASEPTwoPin
