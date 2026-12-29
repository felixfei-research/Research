import ASEPActualPalmMarkedTransitionCK
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

theorem actualPalmMarkedArrowSumEnvironment (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:ActualPalmObservable)
    (u:ActualPalmMarkedState):
    actualPalmMarkedArrowSum p S (fun z=>F z.1) u=actualPalmFiniteArrowSum p S F u.1:=by
  unfold actualPalmMarkedArrowSum actualPalmFiniteArrowSum
  simp_rw [actualPalmMarkedArrowEnvironment]

theorem actualPalmMarkedArrowIterateEnvironment (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:ActualPalmObservable)
    (k:ℕ) (u:ActualPalmMarkedState):
    actualPalmMarkedArrowIterate p S (fun z=>F z.1) k u=actualPalmFiniteArrowIterate p S F k u.1:=by
  induction k generalizing u with
  | zero=>rfl
  | succ k ih=>
    rw [actualPalmMarkedArrowIterate,actualPalmFiniteArrowIterate]
    have h:actualPalmMarkedArrowIterate p S (fun z=>F z.1) k=fun z=>actualPalmFiniteArrowIterate p S F k z.1:=funext ih
    rw [h,actualPalmMarkedArrowSumEnvironment]

theorem actualPalmMarkedArrowPoissonEnvironment (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:ActualPalmObservable)
    (t:ℝ) (u:ActualPalmMarkedState):
    actualPalmMarkedArrowPoisson p S (fun z=>F z.1) t u=actualPalmFiniteArrowPoisson p S F t u.1:=by
  unfold actualPalmMarkedArrowPoisson actualPalmFiniteArrowPoisson
  simp_rw [actualPalmMarkedArrowIterateEnvironment]

theorem actualPalmMarkedInfiniteEnvironment (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure) (u:ActualPalmMarkedState):
    (actualPalmMarkedInfiniteSupSemigroup p hp t ht (actualPalmMarkedSlice univ F)).1 u=
      (actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht F).1 u.1:=by
  let G:=actualPalmMarkedSlice univ F
  let E:=actualPalmMarkedBoundedEval u
  let E':=actualPalmBoundedEval u.1
  have H:=(E.continuous.tendsto _).comp (actualPalmMarkedInfiniteSupStepLimit p hp t ht G)
  have H':=(E'.continuous.tendsto _).comp (actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp t ht F)
  have he:∀n:ℕ,E (actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t G.1)=
      E' (actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1):=by
    intro n
    change actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t G.1 u=
      actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1 u.1
    rw [actualPalmMarkedBoundedFiniteSemigroupApply,actualPalmBoundedFiniteSemigroupApply]
    have h:(G.1:ActualPalmMarkedObservable)=fun z=>F.1 z.1:=by
      funext z
      change actualPalmMarkedSliceBounded univ F.1 z=_
      rw [actualPalmMarkedSliceBoundedApply]
      simp
    rw [h,actualPalmMarkedArrowPoissonEnvironment]
  exact tendsto_nhds_unique (H.congr he) H'

theorem actualPalmMarkedTransitionEnvironment (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (u:ActualPalmMarkedState):
    Measure.map Prod.fst (actualPalmMarkedTransitionMeasure p hp t ht u)=actualPalmTransitionMeasure ρ hρ hρ1 p hp t ht u.1:=by
  let μ:=actualPalmMarkedTransitionMeasure p hp t ht u
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedTransitionProbability p hp t ht u
  haveI:IsProbabilityMeasure (Measure.map Prod.fst μ):=⟨by rw [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  apply actualPalmCylinderProbabilityMeasureExt
  intro A hA
  rw [Measure.map_apply measurable_fst (actualPalmCylinderSetMeasurable hA)]
  have hB:ActualPalmMarkedCylinderSet (Prod.fst ⁻¹' A):=by
    obtain ⟨V,hV⟩:=hA
    exact ⟨V,fun η ξ c h=>hV η ξ h⟩
  rw [actualPalmMarkedTransitionCylinder p hp t ht u _ hB,actualPalmTransitionMeasureCylinder ρ hρ hρ1 p hp t ht u.1 A hA]
  have he:actualPalmMarkedSetIndicator (Prod.fst ⁻¹' A) hB=actualPalmMarkedSlice univ (actualPalmCylinderIndicator A hA):=by
    apply Subtype.ext;apply lp.ext;funext z
    rw [actualPalmMarkedSetIndicatorApply]
    change (if z.1∈A then (1:ℂ) else 0)=actualPalmMarkedSliceBounded univ (actualPalmCylinderIndicator A hA).1 z
    rw [actualPalmMarkedSliceBoundedApply,actualPalmCylinderIndicatorApply]
    simp
  rw [he,actualPalmMarkedInfiniteEnvironment ρ hρ hρ1 p hp t ht]

#print axioms actualPalmMarkedArrowSumEnvironment
#print axioms actualPalmMarkedArrowIterateEnvironment
#print axioms actualPalmMarkedArrowPoissonEnvironment
#print axioms actualPalmMarkedInfiniteEnvironment
#print axioms actualPalmMarkedTransitionEnvironment
end
end ASEPTwoPin
