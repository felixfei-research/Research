import ASEPFiniteRangeMarkedTransitionCK
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

theorem asepFiniteRangeMarkedArrowSumEnvironment (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ActualPalmObservable)
    (u:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedArrowSum D p S (fun z=>F z.1) u=asepFiniteRangeFiniteArrowSum D p S F u.1:=by
  unfold asepFiniteRangeMarkedArrowSum asepFiniteRangeFiniteArrowSum
  simp_rw [asepFiniteRangeMarkedArrowEnvironment]

theorem asepFiniteRangeMarkedArrowIterateEnvironment (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ActualPalmObservable)
    (k:ℕ) (u:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedArrowIterate D p S (fun z=>F z.1) k u=asepFiniteRangeFiniteArrowIterate D p S F k u.1:=by
  induction k generalizing u with
  | zero=>rfl
  | succ k ih=>
    rw [asepFiniteRangeMarkedArrowIterate,asepFiniteRangeFiniteArrowIterate]
    have h:asepFiniteRangeMarkedArrowIterate D p S (fun z=>F z.1) k=fun z=>asepFiniteRangeFiniteArrowIterate D p S F k z.1:=funext ih
    rw [h,asepFiniteRangeMarkedArrowSumEnvironment]

theorem asepFiniteRangeMarkedArrowPoissonEnvironment (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ActualPalmObservable)
    (t:ℝ) (u:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedArrowPoisson D p S (fun z=>F z.1) t u=asepFiniteRangeFiniteArrowPoisson D p S F t u.1:=by
  unfold asepFiniteRangeMarkedArrowPoisson asepFiniteRangeFiniteArrowPoisson
  simp_rw [asepFiniteRangeMarkedArrowIterateEnvironment]

theorem asepFiniteRangeMarkedInfiniteEnvironment (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (t:ℝ) (ht:0≤t) (F:actualPalmCylinderSupClosure) (u:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht (asepFiniteRangeMarkedSlice D univ F)).1 u=
      (asepFiniteRangeInfiniteSupSemigroup ρ hρ hρ1 D p hp t ht F).1 u.1:=by
  let G:=asepFiniteRangeMarkedSlice D univ F
  let E:=asepFiniteRangeMarkedBoundedEval D u
  let E':=actualPalmBoundedEval u.1
  have H:=(E.continuous.tendsto _).comp (asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht G)
  have H':=(E'.continuous.tendsto _).comp (asepFiniteRangeInfiniteSupStepLimit ρ hρ hρ1 D p hp t ht F)
  have he:∀n:ℕ,E (asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t G.1)=
      E' (asepFiniteRangeBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1):=by
    intro n
    change asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t G.1 u=
      asepFiniteRangeBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1 u.1
    rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply,asepFiniteRangeBoundedFiniteSemigroupApply]
    have h:(G.1:ASEPFiniteRangeMarkedObservable D)=fun z=>F.1 z.1:=by
      funext z
      change asepFiniteRangeMarkedSliceBounded D univ F.1 z=_
      rw [asepFiniteRangeMarkedSliceBoundedApply]
      simp
    rw [h,asepFiniteRangeMarkedArrowPoissonEnvironment]
  exact tendsto_nhds_unique (H.congr he) H'

#print axioms asepFiniteRangeMarkedArrowSumEnvironment
#print axioms asepFiniteRangeMarkedArrowIterateEnvironment
#print axioms asepFiniteRangeMarkedArrowPoissonEnvironment
#print axioms asepFiniteRangeMarkedInfiniteEnvironment
end
end ASEPTwoPin
