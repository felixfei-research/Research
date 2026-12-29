import ASEPActualPalmMarkedInitialKernel
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

theorem actualPalmMarkedFinSnocMeasurable (n:ℕ):
    Measurable (fun q:(Fin n→ActualPalmMarkedState)×ActualPalmMarkedState=>Fin.snoc (α:=fun _=>ActualPalmMarkedState) q.1 q.2):=by
  apply measurable_pi_lambda
  intro i
  induction i using Fin.lastCases
  · simpa only [Fin.snoc_last] using (measurable_snd:Measurable (Prod.snd:((Fin n→ActualPalmMarkedState)×ActualPalmMarkedState)→ActualPalmMarkedState))
  · rename_i j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

def actualPalmMarkedAppendLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+1)→ActualPalmMarkedState)) (t:ℝ) (ht:0≤t):Measure (Fin (n+2)→ActualPalmMarkedState):=
  Measure.map (fun q:(Fin (n+1)→ActualPalmMarkedState)×ActualPalmMarkedState=>Fin.snoc (α:=fun _=>ActualPalmMarkedState) q.1 q.2)
      (μ.compProd ((actualPalmMarkedMarkovKernel p hp t ht).comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)))

theorem actualPalmMarkedAppendLawProbability (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+1)→ActualPalmMarkedState)) [IsProbabilityMeasure μ] (t:ℝ) (ht:0≤t):
    IsProbabilityMeasure (actualPalmMarkedAppendLaw ρ hρ hρ1 p hp n μ t ht):=by
  let K:Kernel (Fin (n+1)→ActualPalmMarkedState) ActualPalmMarkedState:=(actualPalmMarkedMarkovKernel p hp t ht).comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
  haveI:IsMarkovKernel K:=inferInstance
  haveI:IsProbabilityMeasure (μ.compProd K):=inferInstance
  constructor
  rw [actualPalmMarkedAppendLaw,Measure.map_apply (actualPalmMarkedFinSnocMeasurable (n+1)) MeasurableSet.univ,Set.preimage_univ]
  exact measure_univ

theorem actualPalmMarkedAppendLawPrefix (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+1)→ActualPalmMarkedState)) [IsProbabilityMeasure μ] (t:ℝ) (ht:0≤t):
    Measure.map (fun h:Fin (n+2)→ActualPalmMarkedState=>Fin.init h) (actualPalmMarkedAppendLaw ρ hρ hρ1 p hp n μ t ht)=μ:=by
  let K:Kernel (Fin (n+1)→ActualPalmMarkedState) ActualPalmMarkedState:=(actualPalmMarkedMarkovKernel p hp t ht).comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
  haveI:IsMarkovKernel K:=inferInstance
  rw [actualPalmMarkedAppendLaw,Measure.map_map (measurable_pi_lambda (fun h:Fin (n+2)→ActualPalmMarkedState=>Fin.init h) fun i=>measurable_pi_apply i.castSucc) (actualPalmMarkedFinSnocMeasurable (n+1))]
  change Measure.map (fun q:(Fin (n+1)→ActualPalmMarkedState)×ActualPalmMarkedState=>Fin.init (Fin.snoc (α:=fun _=>ActualPalmMarkedState) q.1 q.2)) (μ.compProd K)=μ
  simp_rw [Fin.init_snoc]
  exact Measure.fst_compProd μ K

def actualPalmMarkedFiniteGridLaw (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i):
    (n:ℕ)→(τ:Fin (n+1)→ℝ≥0)→Monotone τ→Measure (Fin (n+1)→ActualPalmMarkedState)
  | 0, τ, _=>Measure.map (fun u _=>u) (actualPalmMarkedInitialAt ρ hρ hρ1 p hp (τ 0) (τ 0).2)
  | n+1, τ, hτ=>actualPalmMarkedAppendLaw ρ hρ hρ1 p hp n
      (actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n (Fin.init τ) (fun i j h=>hτ h))
      ((τ (Fin.last (n+1)):ℝ)-(τ ((Fin.last n).castSucc):ℝ))
      (sub_nonneg.mpr (by exact_mod_cast hτ (Fin.le_last _)))

theorem actualPalmMarkedFiniteGridProbability (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→ℝ≥0) (hτ:Monotone τ):IsProbabilityMeasure (actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n τ hτ):=by
  induction n with
  | zero=>
    haveI:=actualPalmMarkedInitialAtProbability ρ hρ hρ1 p hp (τ 0) (τ 0).2
    constructor
    rw [actualPalmMarkedFiniteGridLaw,Measure.map_apply (measurable_pi_lambda (fun η:ActualPalmMarkedState=>fun _:Fin 1=>η) fun _=>measurable_id) MeasurableSet.univ,Set.preimage_univ,measure_univ]
  | succ n ih=>
    rw [actualPalmMarkedFiniteGridLaw]
    haveI:=ih (Fin.init τ) (fun i j h=>hτ h)
    exact actualPalmMarkedAppendLawProbability ρ hρ hρ1 p hp _ _ _ _

theorem actualPalmMarkedFiniteGridPrefix (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+2)→ℝ≥0) (hτ:Monotone τ):
    Measure.map (fun h:Fin (n+2)→ActualPalmMarkedState=>Fin.init h) (actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp (n+1) τ hτ)=
      actualPalmMarkedFiniteGridLaw ρ hρ hρ1 p hp n (Fin.init τ) (fun i j h=>hτ h):=by
  rw [actualPalmMarkedFiniteGridLaw]
  haveI:=actualPalmMarkedFiniteGridProbability ρ hρ hρ1 p hp n (Fin.init τ) (fun i j h=>hτ h)
  exact actualPalmMarkedAppendLawPrefix ρ hρ hρ1 p hp _ _ _ _

#print axioms actualPalmMarkedAppendLawProbability
#print axioms actualPalmMarkedAppendLawPrefix
#print axioms actualPalmMarkedFiniteGridProbability
#print axioms actualPalmMarkedFiniteGridPrefix
end
end ASEPTwoPin
