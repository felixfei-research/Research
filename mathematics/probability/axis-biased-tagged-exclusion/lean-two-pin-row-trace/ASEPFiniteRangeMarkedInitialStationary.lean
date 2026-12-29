import ASEPFiniteRangeEnvironmentStationary
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedInitialStationary (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site)
    (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t):
    Measure.map Prod.fst (asepFiniteRangeMarkedInitialAt D ρ hρ hρ1 p hp t ht)=actualPalmBernoulliMeasure ρ hρ hρ1:=by
  let ν:=asepFiniteRangeMarkedInitialMeasure D ρ hρ hρ1
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  let K:=asepFiniteRangeMarkedTransitionMeasure D p hp t ht
  haveI:IsProbabilityMeasure ν:=asepFiniteRangeMarkedInitialProbability D ρ hρ hρ1
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  symm
  apply actualPalmCylinderProbabilityMeasureExt
  intro s hs
  have hS:MeasurableSet s:=actualPalmCylinderSetMeasurable hs
  unfold asepFiniteRangeMarkedInitialAt
  rw [Measure.map_apply measurable_fst hS,Measure.bind_apply (measurable_fst hS) (asepFiniteRangeMarkedTransitionMeasureMeasurable D p hp t ht).aemeasurable]
  change μ s=∫⁻u,K u (Prod.fst ⁻¹' s) ∂ν
  have he:∀u,K u (Prod.fst ⁻¹' s)=asepFiniteRangeEnvironmentTransition D p hp t ht u.1 s:=by
    intro u
    rw [←Measure.map_apply measurable_fst hS,asepFiniteRangeMarkedEnvironmentTransitionExact ρ hρ hρ1 D p hp t ht]
  simp_rw [he]
  unfold ν asepFiniteRangeMarkedInitialMeasure
  have hm:Measurable (fun u:ASEPFiniteRangeMarkedState D=>asepFiniteRangeEnvironmentTransition D p hp t ht u.1 s):=
    (Measure.measurable_coe hS).comp ((asepFiniteRangeEnvironmentTransitionMeasurable D p hp t ht).comp measurable_fst)
  have hmap:Measurable (fun η:ActualPalmConfig=>(η,fun _:{z:Site // z∈D}=>0)):=measurable_id.prodMk measurable_const
  rw [lintegral_map hm hmap]
  change μ s=∫⁻η,asepFiniteRangeEnvironmentTransition D p hp t ht η s ∂μ
  rw [←Measure.bind_apply hS (asepFiniteRangeEnvironmentTransitionMeasurable D p hp t ht).aemeasurable,asepFiniteRangeEnvironmentStationary ρ hρ hρ1 D hD p hp t ht]

#print axioms asepFiniteRangeMarkedInitialStationary
end
end ASEPTwoPin
