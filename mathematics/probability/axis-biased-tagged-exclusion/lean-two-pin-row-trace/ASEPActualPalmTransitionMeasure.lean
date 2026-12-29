import ASEPActualPalmPositiveMeasureIntegral
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 6000000

theorem actualPalmInfiniteSupPositive (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure) (hF:∀η,0≤(F.1 η).re) (η:Site→Bool):
    0≤((actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht F).1 η).re:=by
  let E:=actualPalmBoundedEval η
  have H:= (E.continuous.tendsto _).comp (actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp t ht F)
  have h:=Complex.continuous_re.continuousAt.tendsto.comp H
  apply ge_of_tendsto h
  apply Eventually.of_forall
  intro n
  change 0≤((actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1) η).re
  rw [actualPalmBoundedFiniteSemigroupApply]
  exact actualPalmFiniteArrowPoissonReNonneg p hp _ F.1 hF t ht η

theorem actualPalmInfiniteSupPreservesOne (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (η:Site→Bool):
    (actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht (actualPalmCylinderIndicator univ ⟨∅,fun _ _ _=>Iff.rfl⟩)).1 η=1:=by
  let F:=actualPalmCylinderIndicator univ ⟨∅,fun _ _ _=>Iff.rfl⟩
  have hF:(fun η=>F.1 η)=fun _=>(1:ℂ):=by funext η;rw [actualPalmCylinderIndicatorApply];simp
  let E:=actualPalmBoundedEval η
  have H:= (E.continuous.tendsto _).comp (actualPalmInfiniteSupStepLimit ρ hρ hρ1 p hp t ht F)
  have h(n:ℕ):E (actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1)=1:=by
    change actualPalmBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1 η=1
    rw [actualPalmBoundedFiniteSemigroupApply]
    change actualPalmFiniteArrowPoisson p (actualPalmArrowSquareCutoff n) (fun η=>F.1 η) t η=1
    rw [hF,actualPalmFiniteArrowPoissonConstant]
  exact tendsto_nhds_unique H (tendsto_const_nhds.congr (fun n=>(h n).symm))

def actualPalmTransitionFunctional (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (η:Site→Bool):actualPalmCylinderSupClosure→L[ℂ]ℂ:=
  (actualPalmBoundedEval η).comp (actualPalmCylinderSupClosure.subtypeL.comp (actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht))

def actualPalmTransitionMeasure (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (η:Site→Bool):Measure (Site→Bool):=
  actualPalmPositiveMeasure (actualPalmTransitionFunctional ρ hρ hρ1 p hp t ht η)
    (fun F hF=>actualPalmInfiniteSupPositive ρ hρ hρ1 p hp t ht F hF η)

theorem actualPalmTransitionMeasureProbability (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (η:Site→Bool):
    IsProbabilityMeasure (actualPalmTransitionMeasure ρ hρ hρ1 p hp t ht η):=by
  apply actualPalmPositiveMeasureProbability
  change ((actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht (actualPalmCylinderIndicator univ ⟨∅,fun _ _ _=>Iff.rfl⟩)).1 η).re=1
  rw [actualPalmInfiniteSupPreservesOne]
  simp

theorem actualPalmTransitionMeasureSupIntegral (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (η:Site→Bool) (F:actualPalmCylinderSupClosure):
    (∫ξ,F.1 ξ ∂actualPalmTransitionMeasure ρ hρ hρ1 p hp t ht η)=
      (actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht F).1 η:=by
  apply actualPalmPositiveSupIntegral
  change ((actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht (actualPalmCylinderIndicator univ ⟨∅,fun _ _ _=>Iff.rfl⟩)).1 η).re=1
  rw [actualPalmInfiniteSupPreservesOne];simp

theorem actualPalmTransitionMeasureCylinder (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (η:Site→Bool) (s:Set (Site→Bool)) (hs:ActualPalmCylinderSet s):
    actualPalmTransitionMeasure ρ hρ hρ1 p hp t ht η s=
      ENNReal.ofReal ((actualPalmInfiniteSupSemigroup ρ hρ hρ1 p hp t ht (actualPalmCylinderIndicator s hs)).1 η).re:=by
  unfold actualPalmTransitionMeasure
  rw [actualPalmPositiveMeasureCylinder _ _ _ hs]
  unfold actualPalmPositiveContent;rw [dif_pos hs];rfl

#print axioms actualPalmInfiniteSupPositive
#print axioms actualPalmInfiniteSupPreservesOne
#print axioms actualPalmTransitionMeasureProbability
#print axioms actualPalmTransitionMeasureSupIntegral
#print axioms actualPalmTransitionMeasureCylinder
end
end ASEPTwoPin
