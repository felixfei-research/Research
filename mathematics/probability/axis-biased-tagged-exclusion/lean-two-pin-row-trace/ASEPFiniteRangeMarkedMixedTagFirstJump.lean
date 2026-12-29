import ASEPFiniteRangeMarkedFiniteSupportTaylor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedMixedTagTest (D:Finset Site) (F:ActualPalmObservable) (i:{z:Site // z∈D}) (u z:(ASEPFiniteRangeMarkedState D)):ℂ:=
  if u.2 i<z.2 i then F z.1-F u.1 else 0

theorem asepFiniteRangeMarkedMixedTagTestSupport (D:Finset Site) (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (i:{z:Site // z∈D}) (u:(ASEPFiniteRangeMarkedState D)):
    asepFiniteRangeMarkedSupport D V (asepFiniteRangeMarkedMixedTagTest D F i u):=by
  intro η ξ c h
  unfold asepFiniteRangeMarkedMixedTagTest
  dsimp only
  rw [hF η ξ h]

theorem asepFiniteRangeMarkedMixedTagTestBound (D:Finset Site) (F:ActualPalmObservable) (M:ℝ) (hM:∀η,‖F η‖≤M)
    (i:{z:Site // z∈D}) (u z:(ASEPFiniteRangeMarkedState D)):‖asepFiniteRangeMarkedMixedTagTest D F i u z‖≤2*M:=by
  unfold asepFiniteRangeMarkedMixedTagTest
  split_ifs with h
  · exact (norm_sub_le _ _).trans (by linarith [hM z.1,hM u.1])
  · rw [norm_zero]
    linarith [(norm_nonneg _).trans (hM u.1)]

def asepFiniteRangeMarkedMixedTagTestSup (D:Finset Site) (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (i:{z:Site // z∈D}) (u:(ASEPFiniteRangeMarkedState D)):(asepFiniteRangeMarkedSupClosure D):=
  ⟨asepFiniteRangeMarkedBoundedOf D (asepFiniteRangeMarkedMixedTagTest D F i u) (2*M) (asepFiniteRangeMarkedMixedTagTestBound D F M hM i u),
    (asepFiniteRangeMarkedSubmodule D).le_topologicalClosure ⟨V,asepFiniteRangeMarkedMixedTagTestSupport D V F hF i u⟩⟩

theorem asepFiniteRangeMarkedMixedTagTestGenerator (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site)
    (F:ActualPalmObservable) (i:{z:Site // z∈D}) (u:(ASEPFiniteRangeMarkedState D)):
    asepFiniteRangeMarkedLocalGeneratorLinear D p S (asepFiniteRangeMarkedMixedTagTest D F i u) u=
      if asepFiniteRangeArrowGate (i.val,none) u.1=true then (p i:ℂ)*(F (asepFiniteRangeArrowUpdate (i.val,none) u.1)-F u.1) else 0:=by
  change asepFiniteRangeMarkedLocalGenerator D p S (asepFiniteRangeMarkedMixedTagTest D F i u) u=_
  unfold asepFiniteRangeMarkedLocalGenerator asepFiniteRangeMarkedArrowSum
  have h0:asepFiniteRangeMarkedMixedTagTest D F i u u=0:=by simp [asepFiniteRangeMarkedMixedTagTest]
  have hb:∀j:Site,∀x:Site,asepFiniteRangeMarkedMixedTagTest D F i u (asepFiniteRangeMarkedArrowUpdate D (j,some x) u)=0:=by
    intro j x
    unfold asepFiniteRangeMarkedMixedTagTest
    rw [asepFiniteRangeMarkedArrowCount D _ _ i]
    simp
  simp_rw [h0,hb,Finset.sum_const_zero,zero_add,mul_zero,sub_zero]
  rw [Finset.sum_eq_single i.val]
  · unfold asepFiniteRangeMarkedMixedTagTest
    rw [asepFiniteRangeMarkedArrowCount D _ _ i,asepFiniteRangeMarkedArrowEnvironment]
    by_cases h:asepFiniteRangeArrowGate (i.val,none) u.1=true <;> simp [h]
  · intro j _ hj
    unfold asepFiniteRangeMarkedMixedTagTest
    rw [asepFiniteRangeMarkedArrowCount D _ _ i]
    simp [hj]
  · intro h;exact (h i.2).elim

theorem asepFiniteRangeMarkedMixedTagTransitionFirstJump (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i)
    (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (M:ℝ) (hM:∀η,‖F η‖≤M) (i:{z:Site // z∈D}) (u:(ASEPFiniteRangeMarkedState D)) (t:ℝ) (ht:0≤t)
    (hsmall:(8*(∑i∈D,p i))*t≤1/2):
    ‖(∫z,asepFiniteRangeMarkedMixedTagTest D F i u z ∂asepFiniteRangeMarkedTransitionMeasure D p hp t ht u)-
      (t:ℂ)*(if asepFiniteRangeArrowGate (i.val,none) u.1=true then (p i:ℂ)*(F (asepFiniteRangeArrowUpdate (i.val,none) u.1)-F u.1) else 0)‖≤
        (2*M)*((8*(∑i∈D,p i))*t)^2*actualPalmMarkedTaylorTailConstant V.card:=by
  let Q:=asepFiniteRangeMarkedMixedTagTestSup D V F hF M hM i u
  have hQ:‖Q‖≤2*M:=by
    rw [←Submodule.norm_coe]
    exact lp.norm_le_of_forall_le (by linarith [(norm_nonneg _).trans (hM u.1)]) (asepFiniteRangeMarkedMixedTagTestBound D F M hM i u)
  have H:=asepFiniteRangeMarkedFiniteSupportSemigroupTaylorError D p hp V.card V (by omega) Q (asepFiniteRangeMarkedMixedTagTestSupport D V F hF i u) t ht hsmall u
  dsimp only at H
  change ‖(asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht Q).1 u-asepFiniteRangeMarkedMixedTagTest D F i u u-
    (t:ℂ)*asepFiniteRangeMarkedLocalGeneratorLinear D p _ (asepFiniteRangeMarkedMixedTagTest D F i u) u‖≤_ at H
  rw [asepFiniteRangeMarkedMixedTagTestGenerator,show asepFiniteRangeMarkedMixedTagTest D F i u u=0 by simp [asepFiniteRangeMarkedMixedTagTest],sub_zero] at H
  have he:=asepFiniteRangeMarkedTransitionSupIntegral D p hp t ht u Q
  change (∫z,asepFiniteRangeMarkedMixedTagTest D F i u z ∂asepFiniteRangeMarkedTransitionMeasure D p hp t ht u)=_ at he
  rw [he]
  exact H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ (sq_nonneg _)) (actualPalmMarkedTaylorTailConstantNonneg _))

#print axioms asepFiniteRangeMarkedMixedTagTestSupport
#print axioms asepFiniteRangeMarkedMixedTagTestBound
#print axioms asepFiniteRangeMarkedMixedTagTestGenerator
#print axioms asepFiniteRangeMarkedMixedTagTransitionFirstJump
end
end ASEPTwoPin
