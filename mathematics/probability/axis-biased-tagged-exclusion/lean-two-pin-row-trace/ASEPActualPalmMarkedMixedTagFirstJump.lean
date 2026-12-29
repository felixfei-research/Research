import ASEPActualPalmMarkedFiniteSupportTaylor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedMixedTagTest (F:ActualPalmObservable) (i:Fin 4) (u z:ActualPalmMarkedState):ℂ:=
  if u.2 i<z.2 i then F z.1-F u.1 else 0

theorem actualPalmMarkedMixedTagTestSupport (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (i:Fin 4) (u:ActualPalmMarkedState):
    actualPalmMarkedSupport V (actualPalmMarkedMixedTagTest F i u):=by
  intro η ξ c h
  unfold actualPalmMarkedMixedTagTest
  dsimp only
  rw [hF η ξ h]

theorem actualPalmMarkedMixedTagTestBound (F:ActualPalmObservable) (M:ℝ) (hM:∀η,‖F η‖≤M)
    (i:Fin 4) (u z:ActualPalmMarkedState):‖actualPalmMarkedMixedTagTest F i u z‖≤2*M:=by
  unfold actualPalmMarkedMixedTagTest
  split_ifs with h
  · exact (norm_sub_le _ _).trans (by linarith [hM z.1,hM u.1])
  · rw [norm_zero]
    linarith [(norm_nonneg _).trans (hM u.1)]

def actualPalmMarkedMixedTagTestSup (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (i:Fin 4) (u:ActualPalmMarkedState):actualPalmMarkedSupClosure:=
  ⟨actualPalmMarkedBoundedOf (actualPalmMarkedMixedTagTest F i u) (2*M) (actualPalmMarkedMixedTagTestBound F M hM i u),
    actualPalmMarkedSubmodule.le_topologicalClosure ⟨V,actualPalmMarkedMixedTagTestSupport V F hF i u⟩⟩

theorem actualPalmMarkedMixedTagTestGenerator (p:Fin 4→ℝ) (S:Fin 4→Finset Site)
    (F:ActualPalmObservable) (i:Fin 4) (u:ActualPalmMarkedState):
    actualPalmMarkedGeneratorLinear p S (actualPalmMarkedMixedTagTest F i u) u=
      if actualPalmArrowGate (i,none) u.1=true then (p i:ℂ)*(F (actualPalmArrowUpdate (i,none) u.1)-F u.1) else 0:=by
  change actualPalmMarkedFiniteGenerator p S (actualPalmMarkedMixedTagTest F i u) u=_
  unfold actualPalmMarkedFiniteGenerator actualPalmMarkedArrowSum
  have h0:actualPalmMarkedMixedTagTest F i u u=0:=by simp [actualPalmMarkedMixedTagTest]
  have hb:∀j:Fin 4,∀x:Site,actualPalmMarkedMixedTagTest F i u (actualPalmMarkedArrowUpdate (j,some x) u)=0:=by
    intro j x
    unfold actualPalmMarkedMixedTagTest
    rw [actualPalmMarkedArrowCount]
    simp
  simp_rw [h0,hb,Finset.sum_const_zero,zero_add,mul_zero,sub_zero]
  rw [Finset.sum_eq_single i]
  · unfold actualPalmMarkedMixedTagTest
    rw [actualPalmMarkedArrowCount,actualPalmMarkedArrowEnvironment]
    by_cases h:actualPalmArrowGate (i,none) u.1=true <;> simp [h]
  · intro j _ hj
    unfold actualPalmMarkedMixedTagTest
    rw [actualPalmMarkedArrowCount]
    simp [hj]
  · simp

theorem actualPalmMarkedMixedTagTransitionFirstJump (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (i:Fin 4) (u:ActualPalmMarkedState) (t:ℝ) (ht:0≤t)
    (hsmall:(8*(∑i:Fin 4,p i))*t≤1/2):
    ‖(∫z,actualPalmMarkedMixedTagTest F i u z ∂actualPalmMarkedTransitionMeasure p hp t ht u)-
      (t:ℂ)*(if actualPalmArrowGate (i,none) u.1=true then (p i:ℂ)*(F (actualPalmArrowUpdate (i,none) u.1)-F u.1) else 0)‖≤
        (2*M)*((8*(∑i:Fin 4,p i))*t)^2*actualPalmMarkedTaylorTailConstant V.card:=by
  let Q:=actualPalmMarkedMixedTagTestSup V F hF M hM i u
  have hQ:‖Q‖≤2*M:=by
    rw [←Submodule.norm_coe]
    exact lp.norm_le_of_forall_le (by linarith [(norm_nonneg _).trans (hM u.1)]) (actualPalmMarkedMixedTagTestBound F M hM i u)
  have H:=actualPalmMarkedFiniteSupportSemigroupTaylorError p hp V.card V (by omega) Q (actualPalmMarkedMixedTagTestSupport V F hF i u) t ht hsmall u
  dsimp only at H
  change ‖(actualPalmMarkedInfiniteSupSemigroup p hp t ht Q).1 u-actualPalmMarkedMixedTagTest F i u u-
    (t:ℂ)*actualPalmMarkedGeneratorLinear p _ (actualPalmMarkedMixedTagTest F i u) u‖≤_ at H
  rw [actualPalmMarkedMixedTagTestGenerator,show actualPalmMarkedMixedTagTest F i u u=0 by simp [actualPalmMarkedMixedTagTest],sub_zero] at H
  have he:=actualPalmMarkedTransitionSupIntegral p hp t ht u Q
  change (∫z,actualPalmMarkedMixedTagTest F i u z ∂actualPalmMarkedTransitionMeasure p hp t ht u)=_ at he
  rw [he]
  exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ (sq_nonneg _)) (actualPalmMarkedTaylorTailConstantNonneg _))

#print axioms actualPalmMarkedMixedTagTestSupport
#print axioms actualPalmMarkedMixedTagTestBound
#print axioms actualPalmMarkedMixedTagTestGenerator
#print axioms actualPalmMarkedMixedTagTransitionFirstJump
end
end ASEPTwoPin
