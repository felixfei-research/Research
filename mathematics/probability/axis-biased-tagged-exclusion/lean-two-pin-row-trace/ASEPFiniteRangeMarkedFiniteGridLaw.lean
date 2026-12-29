import ASEPFiniteRangeMarkedInitialKernel
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 7000000

theorem asepFiniteRangeMarkedFinSnocMeasurable (D:Finset Site) (n:ℕ):
    Measurable (fun q:(Fin n→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2):=by
  apply measurable_pi_lambda
  intro i
  induction i using Fin.lastCases
  · simpa only [Fin.snoc_last] using (measurable_snd:Measurable (Prod.snd:((Fin n→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D))→(ASEPFiniteRangeMarkedState D)))
  · rename_i j
    simp only [Fin.snoc_castSucc]
    exact (measurable_pi_apply j).comp measurable_fst

def asepFiniteRangeMarkedAppendLaw (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+1)→(ASEPFiniteRangeMarkedState D))) (t:ℝ) (ht:0≤t):Measure (Fin (n+2)→(ASEPFiniteRangeMarkedState D)):=
  Measure.map (fun q:(Fin (n+1)→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2)
      (μ.compProd ((asepFiniteRangeMarkedMarkovKernel D p hp t ht).comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)))

theorem asepFiniteRangeMarkedAppendLawProbability (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+1)→(ASEPFiniteRangeMarkedState D))) [IsProbabilityMeasure μ] (t:ℝ) (ht:0≤t):
    IsProbabilityMeasure (asepFiniteRangeMarkedAppendLaw D ρ hρ hρ1 p hp n μ t ht):=by
  let K:Kernel (Fin (n+1)→(ASEPFiniteRangeMarkedState D)) (ASEPFiniteRangeMarkedState D):=(asepFiniteRangeMarkedMarkovKernel D p hp t ht).comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
  haveI:IsMarkovKernel K:=inferInstance
  haveI:IsProbabilityMeasure (μ.compProd K):=inferInstance
  constructor
  rw [asepFiniteRangeMarkedAppendLaw,Measure.map_apply (asepFiniteRangeMarkedFinSnocMeasurable D (n+1)) MeasurableSet.univ,Set.preimage_univ]
  exact measure_univ

theorem asepFiniteRangeMarkedAppendLawPrefix (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (μ:Measure (Fin (n+1)→(ASEPFiniteRangeMarkedState D))) [IsProbabilityMeasure μ] (t:ℝ) (ht:0≤t):
    Measure.map (fun h:Fin (n+2)→(ASEPFiniteRangeMarkedState D)=>Fin.init h) (asepFiniteRangeMarkedAppendLaw D ρ hρ hρ1 p hp n μ t ht)=μ:=by
  let K:Kernel (Fin (n+1)→(ASEPFiniteRangeMarkedState D)) (ASEPFiniteRangeMarkedState D):=(asepFiniteRangeMarkedMarkovKernel D p hp t ht).comap (fun h=>h (Fin.last n)) (measurable_pi_apply _)
  haveI:IsMarkovKernel K:=inferInstance
  rw [asepFiniteRangeMarkedAppendLaw,Measure.map_map (measurable_pi_lambda (fun h:Fin (n+2)→(ASEPFiniteRangeMarkedState D)=>Fin.init h) fun i=>measurable_pi_apply i.castSucc) (asepFiniteRangeMarkedFinSnocMeasurable D (n+1))]
  change Measure.map (fun q:(Fin (n+1)→(ASEPFiniteRangeMarkedState D))×(ASEPFiniteRangeMarkedState D)=>Fin.init (Fin.snoc (α:=fun _=>(ASEPFiniteRangeMarkedState D)) q.1 q.2)) (μ.compProd K)=μ
  simp_rw [Fin.init_snoc]
  exact Measure.fst_compProd μ K

def asepFiniteRangeMarkedFiniteGridLaw (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i):
    (n:ℕ)→(τ:Fin (n+1)→ℝ≥0)→Monotone τ→Measure (Fin (n+1)→(ASEPFiniteRangeMarkedState D))
  | 0, τ, _=>Measure.map (fun u _=>u) (asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp (τ 0) (τ 0).2)
  | n+1, τ, hτ=>asepFiniteRangeMarkedAppendLaw D ρ hρ hρ1 p hp n
      (asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n (Fin.init τ) (fun i j h=>hτ h))
      ((τ (Fin.last (n+1)):ℝ)-(τ ((Fin.last n).castSucc):ℝ))
      (sub_nonneg.mpr (by exact_mod_cast hτ (Fin.le_last _)))

theorem asepFiniteRangeMarkedFiniteGridProbability (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+1)→ℝ≥0) (hτ:Monotone τ):IsProbabilityMeasure (asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n τ hτ):=by
  induction n with
  | zero=>
    haveI:=asepFiniteRangeMarkedInitialAtProbability D ρ hρ hρ1 p hp (τ 0) (τ 0).2
    constructor
    rw [asepFiniteRangeMarkedFiniteGridLaw,Measure.map_apply (measurable_pi_lambda (fun η:(ASEPFiniteRangeMarkedState D)=>fun _:Fin 1=>η) fun _=>measurable_id) MeasurableSet.univ,Set.preimage_univ,measure_univ]
  | succ n ih=>
    rw [asepFiniteRangeMarkedFiniteGridLaw]
    haveI:=ih (Fin.init τ) (fun i j h=>hτ h)
    exact asepFiniteRangeMarkedAppendLawProbability D ρ hρ hρ1 p hp _ _ _ _

theorem asepFiniteRangeMarkedFiniteGridPrefix (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (n:ℕ) (τ:Fin (n+2)→ℝ≥0) (hτ:Monotone τ):
    Measure.map (fun h:Fin (n+2)→(ASEPFiniteRangeMarkedState D)=>Fin.init h) (asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp (n+1) τ hτ)=
      asepFiniteRangeMarkedFiniteGridLaw D ρ hρ hρ1 p hp n (Fin.init τ) (fun i j h=>hτ h):=by
  rw [asepFiniteRangeMarkedFiniteGridLaw]
  haveI:=asepFiniteRangeMarkedFiniteGridProbability D ρ hρ hρ1 p hp n (Fin.init τ) (fun i j h=>hτ h)
  exact asepFiniteRangeMarkedAppendLawPrefix D ρ hρ hρ1 p hp _ _ _ _

#print axioms asepFiniteRangeMarkedAppendLawProbability
#print axioms asepFiniteRangeMarkedAppendLawPrefix
#print axioms asepFiniteRangeMarkedFiniteGridProbability
#print axioms asepFiniteRangeMarkedFiniteGridPrefix
end
end ASEPTwoPin
