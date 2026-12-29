import ASEPActualPalmMarkedTransitionZeroMonotone
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

def actualPalmMarkedMarkovKernel (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t):
    Kernel ActualPalmMarkedState ActualPalmMarkedState:=
  ⟨actualPalmMarkedTransitionMeasure p hp t ht,actualPalmMarkedTransitionMeasureMeasurable p hp t ht⟩

instance actualPalmMarkedMarkovKernelIsMarkov (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t):
    IsMarkovKernel (actualPalmMarkedMarkovKernel p hp t ht):=
  ⟨fun u=>actualPalmMarkedTransitionProbability p hp t ht u⟩

theorem actualPalmMarkedMarkovKernelComp (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t v:ℝ) (ht:0≤t) (hv:0≤v):
    (actualPalmMarkedMarkovKernel p hp v hv).comp (actualPalmMarkedMarkovKernel p hp t ht)=
      actualPalmMarkedMarkovKernel p hp (t+v) (add_nonneg ht hv):=by
  apply Kernel.ext
  intro u
  rw [Kernel.comp_apply]
  exact actualPalmMarkedTransitionChapmanKolmogorov p hp t v ht hv u

def actualPalmMarkedInitialMeasure (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):Measure ActualPalmMarkedState:=
  Measure.map (fun η:ActualPalmConfig=>(η,fun _:Fin 4=>0)) (actualPalmBernoulliMeasure ρ hρ hρ1)

theorem actualPalmMarkedInitialProbability (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    IsProbabilityMeasure (actualPalmMarkedInitialMeasure ρ hρ hρ1):=by
  haveI:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  constructor
  unfold actualPalmMarkedInitialMeasure
  have hm:Measurable (fun η:ActualPalmConfig=>(η,fun _:Fin 4=>0)):=
    measurable_id.prodMk measurable_const
  rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]

def actualPalmMarkedInitialAt (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):Measure ActualPalmMarkedState:=
  (actualPalmMarkedInitialMeasure ρ hρ hρ1).bind (actualPalmMarkedTransitionMeasure p hp t ht)

theorem actualPalmMarkedInitialAtProbability (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):IsProbabilityMeasure (actualPalmMarkedInitialAt ρ hρ hρ1 p hp t ht):=by
  haveI:=actualPalmMarkedInitialProbability ρ hρ hρ1
  constructor
  unfold actualPalmMarkedInitialAt
  rw [Measure.bind_apply MeasurableSet.univ (actualPalmMarkedTransitionMeasureMeasurable p hp t ht).aemeasurable]
  have H:∀u,(actualPalmMarkedTransitionMeasure p hp t ht u) univ=1:=fun u=>
    @measure_univ _ _ _ (actualPalmMarkedTransitionProbability p hp t ht u)
  simp_rw [H];simp

theorem actualPalmMarkedInitialAtAdvance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t v:ℝ) (ht:0≤t) (hv:0≤v):
    (actualPalmMarkedInitialAt ρ hρ hρ1 p hp t ht).bind (actualPalmMarkedTransitionMeasure p hp v hv)=
      actualPalmMarkedInitialAt ρ hρ hρ1 p hp (t+v) (add_nonneg ht hv):=by
  unfold actualPalmMarkedInitialAt
  rw [Measure.bind_bind (actualPalmMarkedTransitionMeasureMeasurable p hp t ht).aemeasurable
    (actualPalmMarkedTransitionMeasureMeasurable p hp v hv).aemeasurable]
  simp_rw [actualPalmMarkedTransitionChapmanKolmogorov p hp t v ht hv]

theorem actualPalmMarkedInitialAtZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i):
    actualPalmMarkedInitialAt ρ hρ hρ1 p hp 0 (by norm_num)=actualPalmMarkedInitialMeasure ρ hρ hρ1:=by
  unfold actualPalmMarkedInitialAt
  have he:actualPalmMarkedTransitionMeasure p hp 0 (by norm_num)=Measure.dirac:=funext (actualPalmMarkedTransitionZeroDirac p hp)
  rw [he,Measure.bind_dirac]

#print axioms actualPalmMarkedMarkovKernelComp
#print axioms actualPalmMarkedInitialProbability
#print axioms actualPalmMarkedInitialAtProbability
#print axioms actualPalmMarkedInitialAtAdvance
#print axioms actualPalmMarkedInitialAtZero
end
end ASEPTwoPin
