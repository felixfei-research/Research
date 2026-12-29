import ASEPFiniteRangeMarkedTransitionZeroMonotone
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

def asepFiniteRangeMarkedMarkovKernel (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t):
    Kernel (ASEPFiniteRangeMarkedState D) (ASEPFiniteRangeMarkedState D):=
  ⟨asepFiniteRangeMarkedTransitionMeasure D p hp t ht,asepFiniteRangeMarkedTransitionMeasureMeasurable D p hp t ht⟩

instance asepFiniteRangeMarkedMarkovKernelIsMarkov (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t):
    IsMarkovKernel (asepFiniteRangeMarkedMarkovKernel D p hp t ht):=
  ⟨fun u=>asepFiniteRangeMarkedTransitionProbability D p hp t ht u⟩

theorem asepFiniteRangeMarkedMarkovKernelComp (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t v:ℝ) (ht:0≤t) (hv:0≤v):
    (asepFiniteRangeMarkedMarkovKernel D p hp v hv).comp (asepFiniteRangeMarkedMarkovKernel D p hp t ht)=
      asepFiniteRangeMarkedMarkovKernel D p hp (t+v) (add_nonneg ht hv):=by
  apply Kernel.ext
  intro u
  rw [Kernel.comp_apply]
  exact asepFiniteRangeMarkedTransitionChapmanKolmogorov D p hp t v ht hv u

def asepFiniteRangeMarkedInitialMeasure (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):Measure (ASEPFiniteRangeMarkedState D):=
  Measure.map (fun η:ActualPalmConfig=>(η,fun _:{z:Site // z∈D}=>0)) (actualPalmBernoulliMeasure ρ hρ hρ1)

theorem asepFiniteRangeMarkedInitialProbability (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1):
    IsProbabilityMeasure (asepFiniteRangeMarkedInitialMeasure D ρ hρ hρ1):=by
  haveI:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  constructor
  unfold asepFiniteRangeMarkedInitialMeasure
  have hm:Measurable (fun η:ActualPalmConfig=>(η,fun _:{z:Site // z∈D}=>0)):=
    measurable_id.prodMk measurable_const
  rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]

def asepFiniteRangeMarkedInitialAt (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):Measure (ASEPFiniteRangeMarkedState D):=
  (asepFiniteRangeMarkedInitialMeasure D ρ hρ hρ1).bind (asepFiniteRangeMarkedTransitionMeasure D p hp t ht)

theorem asepFiniteRangeMarkedInitialAtProbability (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):IsProbabilityMeasure (asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp t ht):=by
  haveI:=asepFiniteRangeMarkedInitialProbability D ρ hρ hρ1
  constructor
  unfold asepFiniteRangeMarkedInitialAt
  rw [Measure.bind_apply MeasurableSet.univ (asepFiniteRangeMarkedTransitionMeasureMeasurable D p hp t ht).aemeasurable]
  have H:∀u,(asepFiniteRangeMarkedTransitionMeasure D p hp t ht u) univ=1:=fun u=>
    @measure_univ _ _ _ (asepFiniteRangeMarkedTransitionProbability D p hp t ht u)
  simp_rw [H];simp

theorem asepFiniteRangeMarkedInitialAtAdvance (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t v:ℝ) (ht:0≤t) (hv:0≤v):
    (asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp t ht).bind (asepFiniteRangeMarkedTransitionMeasure D p hp v hv)=
      asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp (t+v) (add_nonneg ht hv):=by
  unfold asepFiniteRangeMarkedInitialAt
  rw [Measure.bind_bind (asepFiniteRangeMarkedTransitionMeasureMeasurable D p hp t ht).aemeasurable
    (asepFiniteRangeMarkedTransitionMeasureMeasurable D p hp v hv).aemeasurable]
  simp_rw [asepFiniteRangeMarkedTransitionChapmanKolmogorov D p hp t v ht hv]

theorem asepFiniteRangeMarkedInitialAtZero (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i):
    asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp 0 (by norm_num)=asepFiniteRangeMarkedInitialMeasure D ρ hρ hρ1:=by
  unfold asepFiniteRangeMarkedInitialAt
  have he:asepFiniteRangeMarkedTransitionMeasure D p hp 0 (by norm_num)=Measure.dirac:=funext (asepFiniteRangeMarkedTransitionZeroDirac D p hp)
  rw [he,Measure.bind_dirac]

#print axioms asepFiniteRangeMarkedMarkovKernelComp
#print axioms asepFiniteRangeMarkedInitialProbability
#print axioms asepFiniteRangeMarkedInitialAtProbability
#print axioms asepFiniteRangeMarkedInitialAtAdvance
#print axioms asepFiniteRangeMarkedInitialAtZero
end
end ASEPTwoPin
