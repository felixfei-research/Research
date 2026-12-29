import ASEPFiniteRangeMarkedInitialKernel
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeEnvironmentTransition (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (η:ActualPalmConfig):Measure ActualPalmConfig:=
  Measure.map Prod.fst (asepFiniteRangeMarkedTransitionMeasure D p hp t ht (η,fun _=>0))

theorem asepFiniteRangeEnvironmentTransitionCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (u:ASEPFiniteRangeMarkedState D) (A:Set ActualPalmConfig) (hA:ActualPalmCylinderSet A):
    Measure.map Prod.fst (asepFiniteRangeMarkedTransitionMeasure D p hp t ht u) A=
      ENNReal.ofReal ((asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht (actualPalmCylinderIndicator A hA)).1 u.1).re:=by
  rw [Measure.map_apply measurable_fst (actualPalmCylinderSetMeasurable hA)]
  have hB:ASEPFiniteRangeMarkedCylinderSet D (Prod.fst ⁻¹' A):=by
    obtain ⟨V,hV⟩:=hA
    exact ⟨V,fun η ξ c h=>hV η ξ h⟩
  rw [asepFiniteRangeMarkedTransitionCylinder D p hp t ht u _ hB]
  have he:asepFiniteRangeMarkedSetIndicator D (Prod.fst ⁻¹' A) hB=asepFiniteRangeMarkedSlice D univ (actualPalmCylinderIndicator A hA):=by
    apply Subtype.ext;apply lp.ext;funext z
    rw [asepFiniteRangeMarkedSetIndicatorApply]
    change (if z.1∈A then (1:ℂ) else 0)=asepFiniteRangeMarkedSliceBounded D univ (actualPalmCylinderIndicator A hA).1 z
    rw [asepFiniteRangeMarkedSliceBoundedApply,actualPalmCylinderIndicatorApply]
    simp
  rw [he,asepFiniteRangeMarkedInfiniteEnvironment ρ hρ hρ1 D p hp t ht]

theorem asepFiniteRangeMarkedEnvironmentTransitionExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t) (u:ASEPFiniteRangeMarkedState D):
    Measure.map Prod.fst (asepFiniteRangeMarkedTransitionMeasure D p hp t ht u)=asepFiniteRangeEnvironmentTransition D p hp t ht u.1:=by
  let μ:=asepFiniteRangeMarkedTransitionMeasure D p hp t ht u
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedTransitionProbability D p hp t ht u
  haveI:IsProbabilityMeasure (Measure.map Prod.fst μ):=⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  apply actualPalmCylinderProbabilityMeasureExt
  intro A hA
  rw [asepFiniteRangeEnvironmentTransitionCylinder ρ hρ hρ1 D p hp t ht u A hA]
  unfold asepFiniteRangeEnvironmentTransition
  rw [asepFiniteRangeEnvironmentTransitionCylinder ρ hρ hρ1 D p hp t ht _ A hA]

theorem asepFiniteRangeEnvironmentTransitionMeasurable (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t):Measurable (asepFiniteRangeEnvironmentTransition D p hp t ht):=by
  apply Measure.measurable_of_measurable_coe
  intro A hA
  unfold asepFiniteRangeEnvironmentTransition
  simp_rw [Measure.map_apply measurable_fst hA]
  exact (Measure.measurable_coe (measurable_fst hA)).comp
    ((asepFiniteRangeMarkedTransitionMeasureMeasurable D p hp t ht).comp (measurable_id.prodMk measurable_const))

theorem asepFiniteRangeEnvironmentTransitionProbability (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (η:ActualPalmConfig):IsProbabilityMeasure (asepFiniteRangeEnvironmentTransition D p hp t ht η):=by
  haveI:=asepFiniteRangeMarkedTransitionProbability D p hp t ht (η,fun _=>0)
  constructor
  unfold asepFiniteRangeEnvironmentTransition
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,measure_univ]

#print axioms asepFiniteRangeEnvironmentTransitionCylinder
#print axioms asepFiniteRangeMarkedEnvironmentTransitionExact
#print axioms asepFiniteRangeEnvironmentTransitionMeasurable
#print axioms asepFiniteRangeEnvironmentTransitionProbability
end
end ASEPTwoPin
