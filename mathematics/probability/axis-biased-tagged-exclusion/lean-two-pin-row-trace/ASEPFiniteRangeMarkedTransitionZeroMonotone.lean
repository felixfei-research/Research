import ASEPFiniteRangeMarkedEnvironmentMarginal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

theorem asepFiniteRangeMarkedInfiniteSupZero (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i):
    asepFiniteRangeMarkedInfiniteSupSemigroup D p hp 0 (by norm_num)=1:=by
  apply ContinuousLinearMap.ext
  intro F
  apply Subtype.ext
  have H:=asepFiniteRangeMarkedInfiniteSupStepLimit D p hp 0 (by norm_num) F
  have h:∀n,asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) 0 F.1=F.1:=by
    intro n
    have h:=asepFiniteRangeMarkedBoundedFiniteSemigroupNatTime D p hp (asepFiniteRangeArrowSquareCutoff n) 0 0
    simp only [Nat.cast_zero,zero_mul,pow_zero] at h
    rw [h,ContinuousLinearMap.one_apply]
  exact tendsto_nhds_unique H (tendsto_const_nhds.congr (fun n=>(h n).symm))

theorem asepFiniteRangeMarkedTransitionZeroDirac (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (u:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedTransitionMeasure D p hp 0 (by norm_num) u=Measure.dirac u:=by
  haveI:IsProbabilityMeasure (asepFiniteRangeMarkedTransitionMeasure D p hp 0 (by norm_num) u):=asepFiniteRangeMarkedTransitionProbability D p hp _ _ _
  apply asepFiniteRangeMarkedCylinderProbabilityMeasureExt D
  intro A hA
  rw [asepFiniteRangeMarkedTransitionCylinder D p hp 0 (by norm_num) u A hA,asepFiniteRangeMarkedInfiniteSupZero]
  change ENNReal.ofReal ((asepFiniteRangeMarkedSetIndicator D A hA).1 u).re=_
  rw [asepFiniteRangeMarkedSetIndicatorApply,Measure.dirac_apply' _ (asepFiniteRangeMarkedCylinderSetMeasurable D A hA)]
  by_cases h:u∈A <;> simp [h,Set.indicator]

theorem asepFiniteRangeMarkedArrowCountMono (D:Finset Site) (a:ASEPFiniteRangeArrowMark) (u:ASEPFiniteRangeMarkedState D):
    u.2≤(asepFiniteRangeMarkedArrowUpdate D a u).2:=by
  intro i
  rw [asepFiniteRangeMarkedArrowCount]
  exact Nat.le_add_right _ _

theorem asepFiniteRangeMarkedArrowIterateCountUp (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site)
    (c:ASEPFiniteRangeCountRegister D) (k:ℕ) (u:ASEPFiniteRangeMarkedState D) (hu:c≤u.2):
    asepFiniteRangeMarkedArrowIterate D p S (fun z=>if c≤z.2 then 1 else 0) k u=(asepFiniteRangeFiniteArrowRate D p S:ℂ)^k:=by
  induction k generalizing u with
  | zero=>simp [asepFiniteRangeMarkedArrowIterate,hu]
  | succ k ih=>
    rw [asepFiniteRangeMarkedArrowIterate]
    unfold asepFiniteRangeMarkedArrowSum
    have h:∀a,asepFiniteRangeMarkedArrowIterate D p S (fun z=>if c≤z.2 then (1:ℂ) else 0) k (asepFiniteRangeMarkedArrowUpdate D a u)=
        (asepFiniteRangeFiniteArrowRate D p S:ℂ)^k:=fun a=>ih _ (hu.trans (asepFiniteRangeMarkedArrowCountMono D a u))
    simp_rw [h]
    unfold asepFiniteRangeFiniteArrowRate
    push_cast
    rw [pow_succ,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp
    ring

theorem asepFiniteRangeMarkedFiniteCountUp (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (t:ℝ)
    (c:ASEPFiniteRangeCountRegister D) (u:ASEPFiniteRangeMarkedState D) (hu:c≤u.2):
    asepFiniteRangeMarkedArrowPoisson D p S (fun z=>if c≤z.2 then 1 else 0) t u=1:=by
  unfold asepFiniteRangeMarkedArrowPoisson
  simp_rw [asepFiniteRangeMarkedArrowIterateCountUp D p S c _ u hu]
  have H:=asepFiniteRangeMarkedArrowPoissonConstant D p S 1 t u
  unfold asepFiniteRangeMarkedArrowPoisson at H
  simp_rw [asepFiniteRangeMarkedArrowIterateConstant,mul_one] at H
  exact H

theorem asepFiniteRangeMarkedTransitionCountUp (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t) (u:ASEPFiniteRangeMarkedState D):
    asepFiniteRangeMarkedTransitionMeasure D p hp t ht u {z|u.2≤z.2}=1:=by
  let A:Set (ASEPFiniteRangeMarkedState D):={z|u.2≤z.2}
  have hA:ASEPFiniteRangeMarkedCylinderSet D A:=⟨∅,fun _ _ _ _=>Iff.rfl⟩
  let F:=asepFiniteRangeMarkedSetIndicator D A hA
  let E:=asepFiniteRangeMarkedBoundedEval D u
  have H:=(E.continuous.tendsto _).comp (asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht F)
  have h:∀n,E (asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1)=1:=by
    intro n
    change asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1 u=1
    rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply]
    have he:(F.1:ASEPFiniteRangeMarkedObservable D)=fun z=>if u.2≤z.2 then 1 else 0:=by funext z;rw [asepFiniteRangeMarkedSetIndicatorApply];rfl
    rw [he,asepFiniteRangeMarkedFiniteCountUp D p _ t u.2 u le_rfl]
  have he:=tendsto_nhds_unique H (tendsto_const_nhds.congr (fun n=>(h n).symm))
  change (asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u=1 at he
  rw [asepFiniteRangeMarkedTransitionCylinder D p hp t ht u A hA,he]
  simp

#print axioms asepFiniteRangeMarkedInfiniteSupZero
#print axioms asepFiniteRangeMarkedTransitionZeroDirac
#print axioms asepFiniteRangeMarkedArrowCountMono
#print axioms asepFiniteRangeMarkedArrowIterateCountUp
#print axioms asepFiniteRangeMarkedFiniteCountUp
#print axioms asepFiniteRangeMarkedTransitionCountUp
end
end ASEPTwoPin
