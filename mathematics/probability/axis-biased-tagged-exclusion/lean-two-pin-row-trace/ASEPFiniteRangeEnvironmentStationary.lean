import ASEPFiniteRangeMarkedEnvironmentTransition
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeBernoulliSemigroupInvariant (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site)
    (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure):
    (∫η,(asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht F).1 η ∂actualPalmBernoulliMeasure ρ hρ hρ1)=
    ∫η,F.1 η ∂actualPalmBernoulliMeasure ρ hρ hρ1:=by
  rw [actualPalmSupObservableIntegral,actualPalmSupObservableIntegral]
  exact asepFiniteRangeSupMeanInvariant ρ hρ hρ1 D hD p hp t ht F

theorem asepFiniteRangeEnvironmentStationary (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site)
    (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t):
    (actualPalmBernoulliMeasure ρ hρ hρ1).bind (asepFiniteRangeEnvironmentTransition D p hp t ht)=actualPalmBernoulliMeasure ρ hρ hρ1:=by
  let μ:=actualPalmBernoulliMeasure ρ hρ hρ1
  let K:=asepFiniteRangeEnvironmentTransition D p hp t ht
  haveI:IsProbabilityMeasure μ:=actualPalmBernoulliMeasureProbability ρ hρ hρ1
  symm
  apply actualPalmCylinderProbabilityMeasureExt
  intro s hs
  rw [Measure.bind_apply (actualPalmCylinderSetMeasurable hs) (asepFiniteRangeEnvironmentTransitionMeasurable D p hp t ht).aemeasurable]
  let F:=actualPalmCylinderIndicator s hs
  let T:=asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht
  have H:∀ξ,K ξ s=ENNReal.ofReal ((T F).1 ξ).re:=fun ξ=>asepFiniteRangeEnvironmentTransitionCylinder ρ hρ hρ1 D p hp t ht (ξ,fun _=>0) s hs
  have hP:∀ξ,0≤((T F).1 ξ).re:=by
    intro ξ
    rw [←asepFiniteRangeMarkedInfiniteEnvironment ρ hρ hρ1 D p hp t ht F (ξ,fun _=>0)]
    apply asepFiniteRangeMarkedInfinitePositive D p hp t ht _ _ _
    intro z
    change 0≤(asepFiniteRangeMarkedSliceBounded D univ F.1 z).re
    rw [asepFiniteRangeMarkedSliceBoundedApply,actualPalmCylinderIndicatorApply]
    simp only [Set.mem_univ,if_true]
    split_ifs <;> simp
  rw [lintegral_congr H,actualPalmSupObservableNonnegativeLIntegral μ (T F) hP]
  rw [asepFiniteRangeBernoulliSemigroupInvariant ρ hρ hρ1 D hD p hp t ht F,actualPalmSupObservableIntegral]
  rw [actualPalmBernoulliMeasureCylinder ρ hρ hρ1 s hs]
  unfold actualPalmCylinderSetMass;rw [dif_pos hs]

#print axioms asepFiniteRangeBernoulliSemigroupInvariant
#print axioms asepFiniteRangeEnvironmentStationary
end
end ASEPTwoPin
