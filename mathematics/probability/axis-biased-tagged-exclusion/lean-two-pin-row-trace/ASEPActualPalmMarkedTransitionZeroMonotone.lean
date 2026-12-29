import ASEPActualPalmMarkedEnvironmentMarginal
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 200000

theorem actualPalmMarkedInfiniteSupZero (p:Fin 4→ℝ) (hp:∀i,0≤p i):
    actualPalmMarkedInfiniteSupSemigroup p hp 0 (by norm_num)=1:=by
  apply ContinuousLinearMap.ext
  intro F
  apply Subtype.ext
  have H:=actualPalmMarkedInfiniteSupStepLimit p hp 0 (by norm_num) F
  have h:∀n,actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) 0 F.1=F.1:=by
    intro n
    have h:=actualPalmMarkedBoundedFiniteSemigroupNatTime p hp (actualPalmArrowSquareCutoff n) 0 0
    simp only [Nat.cast_zero,zero_mul,pow_zero] at h
    rw [h,ContinuousLinearMap.one_apply]
  exact tendsto_nhds_unique H (tendsto_const_nhds.congr (fun n=>(h n).symm))

theorem actualPalmMarkedTransitionZeroDirac (p:Fin 4→ℝ) (hp:∀i,0≤p i) (u:ActualPalmMarkedState):
    actualPalmMarkedTransitionMeasure p hp 0 (by norm_num) u=Measure.dirac u:=by
  haveI:IsProbabilityMeasure (actualPalmMarkedTransitionMeasure p hp 0 (by norm_num) u):=actualPalmMarkedTransitionProbability p hp _ _ _
  apply actualPalmMarkedCylinderProbabilityMeasureExt
  intro A hA
  rw [actualPalmMarkedTransitionCylinder p hp 0 (by norm_num) u A hA,actualPalmMarkedInfiniteSupZero]
  change ENNReal.ofReal ((actualPalmMarkedSetIndicator A hA).1 u).re=_
  rw [actualPalmMarkedSetIndicatorApply,Measure.dirac_apply' _ (actualPalmMarkedCylinderSetMeasurable A hA)]
  by_cases h:u∈A <;> simp [h,Set.indicator]

theorem actualPalmMarkedArrowCountMono (a:ActualPalmArrowMark) (u:ActualPalmMarkedState):
    u.2≤(actualPalmMarkedArrowUpdate a u).2:=by
  intro i
  rw [actualPalmMarkedArrowCount]
  exact Nat.le_add_right _ _

theorem actualPalmMarkedArrowIterateCountUp (p:Fin 4→ℝ) (S:Fin 4→Finset Site)
    (c:ActualPalmCountRegister) (k:ℕ) (u:ActualPalmMarkedState) (hu:c≤u.2):
    actualPalmMarkedArrowIterate p S (fun z=>if c≤z.2 then 1 else 0) k u=(actualPalmFiniteArrowRate p S:ℂ)^k:=by
  induction k generalizing u with
  | zero=>simp [actualPalmMarkedArrowIterate,hu]
  | succ k ih=>
    rw [actualPalmMarkedArrowIterate]
    unfold actualPalmMarkedArrowSum
    have h:∀a,actualPalmMarkedArrowIterate p S (fun z=>if c≤z.2 then (1:ℂ) else 0) k (actualPalmMarkedArrowUpdate a u)=
        (actualPalmFiniteArrowRate p S:ℂ)^k:=fun a=>ih _ (hu.trans (actualPalmMarkedArrowCountMono a u))
    simp_rw [h]
    unfold actualPalmFiniteArrowRate
    push_cast
    rw [pow_succ,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp
    ring

theorem actualPalmMarkedFiniteCountUp (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (t:ℝ)
    (c:ActualPalmCountRegister) (u:ActualPalmMarkedState) (hu:c≤u.2):
    actualPalmMarkedArrowPoisson p S (fun z=>if c≤z.2 then 1 else 0) t u=1:=by
  unfold actualPalmMarkedArrowPoisson
  simp_rw [actualPalmMarkedArrowIterateCountUp p S c _ u hu]
  have H:=actualPalmMarkedArrowPoissonConstant p S 1 t u
  unfold actualPalmMarkedArrowPoisson at H
  simp_rw [actualPalmMarkedArrowIterateConstant,mul_one] at H
  exact H

theorem actualPalmMarkedTransitionCountUp (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t) (u:ActualPalmMarkedState):
    actualPalmMarkedTransitionMeasure p hp t ht u {z|u.2≤z.2}=1:=by
  let A:Set ActualPalmMarkedState:={z|u.2≤z.2}
  have hA:ActualPalmMarkedCylinderSet A:=⟨∅,fun _ _ _ _=>Iff.rfl⟩
  let F:=actualPalmMarkedSetIndicator A hA
  let E:=actualPalmMarkedBoundedEval u
  have H:=(E.continuous.tendsto _).comp (actualPalmMarkedInfiniteSupStepLimit p hp t ht F)
  have h:∀n,E (actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1)=1:=by
    intro n
    change actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1 u=1
    rw [actualPalmMarkedBoundedFiniteSemigroupApply]
    have he:(F.1:ActualPalmMarkedObservable)=fun z=>if u.2≤z.2 then 1 else 0:=by funext z;rw [actualPalmMarkedSetIndicatorApply];rfl
    rw [he,actualPalmMarkedFiniteCountUp p _ t u.2 u le_rfl]
  have he:=tendsto_nhds_unique H (tendsto_const_nhds.congr (fun n=>(h n).symm))
  change (actualPalmMarkedInfiniteSupSemigroup p hp t ht F).1 u=1 at he
  rw [actualPalmMarkedTransitionCylinder p hp t ht u A hA,he]
  simp

#print axioms actualPalmMarkedInfiniteSupZero
#print axioms actualPalmMarkedTransitionZeroDirac
#print axioms actualPalmMarkedArrowCountMono
#print axioms actualPalmMarkedArrowIterateCountUp
#print axioms actualPalmMarkedFiniteCountUp
#print axioms actualPalmMarkedTransitionCountUp
end
end ASEPTwoPin
