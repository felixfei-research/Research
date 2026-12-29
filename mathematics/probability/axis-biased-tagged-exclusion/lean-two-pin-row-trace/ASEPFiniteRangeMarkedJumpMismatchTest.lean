import ASEPFiniteRangeMarkedSingleCountIdentification
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def asepFiniteRangeMarkedJumpMismatchEvent (D:Finset Site) (i:{z:Site // z∈D}) (x:Site) (u:(ASEPFiniteRangeMarkedState D)):Set (ASEPFiniteRangeMarkedState D):=
  {z|u.2 i<z.2 i ∧ (asepFiniteRangeArrowGate (i.val,none) u.1≠true ∨ z.1 x≠u.1 (asepFiniteRangeArrowPermutation (i.val,none) x))}

theorem asepFiniteRangeMarkedJumpMismatchCylinder (D:Finset Site) (i:{z:Site // z∈D}) (x:Site) (u:(ASEPFiniteRangeMarkedState D)):
    ASEPFiniteRangeMarkedCylinderSet D (asepFiniteRangeMarkedJumpMismatchEvent D i x u):=by
  refine ⟨{x},fun η ξ c h=>?_⟩
  change (u.2 i<c i ∧ (_ ∨ η x≠_))↔(u.2 i<c i∧(_ ∨ ξ x≠_))
  rw [h x (Finset.mem_singleton_self _)]

theorem asepFiniteRangeMarkedArrowNotMismatch (D:Finset Site) (i:{z:Site // z∈D}) (x:Site) (u:(ASEPFiniteRangeMarkedState D)) (a:ASEPFiniteRangeArrowMark):
    asepFiniteRangeMarkedArrowUpdate D a u∉asepFiniteRangeMarkedJumpMismatchEvent D i x u:=by
  intro h
  change u.2 i<(asepFiniteRangeMarkedArrowUpdate D a u).2 i∧
    (asepFiniteRangeArrowGate (i.val,none) u.1≠true∨(asepFiniteRangeMarkedArrowUpdate D a u).1 x≠u.1 (asepFiniteRangeArrowPermutation (i.val,none) x)) at h
  have hcount:=h.1
  rw [asepFiniteRangeMarkedArrowCount] at hcount
  by_cases ha:a.2=none∧a.1=i.val∧asepFiniteRangeArrowGate a u.1=true
  · have hae:a=(i.val,none):=Prod.ext ha.2.1 ha.1
    subst a
    have hg:=ha.2.2
    have he:asepFiniteRangeMarkedArrowUpdate D (i.val,none) u=asepFiniteRangeMarkedMoved D (i.val,none) u:=by simp [asepFiniteRangeMarkedArrowUpdate,hg]
    rw [he] at h
    rcases h.2 with hh|hh
    · exact hh hg
    · exact hh rfl
  · simp [ha] at hcount

theorem asepFiniteRangeMarkedJumpMismatchGeneratorZero (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site)
    (i:{z:Site // z∈D}) (x:Site) (u:(ASEPFiniteRangeMarkedState D)):
    asepFiniteRangeMarkedLocalGeneratorLinear D p S (fun z=>if z∈asepFiniteRangeMarkedJumpMismatchEvent D i x u then 1 else 0) u=0:=by
  change asepFiniteRangeMarkedLocalGenerator D p S (fun z=>if z∈asepFiniteRangeMarkedJumpMismatchEvent D i x u then 1 else 0) u=0
  have h:u∉asepFiniteRangeMarkedJumpMismatchEvent D i x u:=by simp [asepFiniteRangeMarkedJumpMismatchEvent]
  unfold asepFiniteRangeMarkedLocalGenerator asepFiniteRangeMarkedArrowSum
  simp_rw [if_neg (asepFiniteRangeMarkedArrowNotMismatch D i x u _)]
  simp [h]

theorem asepFiniteRangeMarkedTransitionJumpMismatchBound (D:Finset Site) (p:Site→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (hsmall:(16*(∑i∈D,p i))*t≤1/2) (i:{z:Site // z∈D}) (x:Site) (u:(ASEPFiniteRangeMarkedState D)):
    asepFiniteRangeMarkedTransitionMeasure D p hp t ht u (asepFiniteRangeMarkedJumpMismatchEvent D i x u)≤
      ENNReal.ofReal (2*((16*(∑i∈D,p i))*t)^2):=by
  let A:=asepFiniteRangeMarkedJumpMismatchEvent D i x u
  have hA:=asepFiniteRangeMarkedJumpMismatchCylinder D i x u
  let F:=asepFiniteRangeMarkedSetIndicator D A hA
  let E:=asepFiniteRangeMarkedBoundedEval D u
  have H:=(E.continuous.tendsto _).comp (asepFiniteRangeMarkedInfiniteSupStepLimit D p hp t ht F)
  have HH:=H.norm
  have he:‖(asepFiniteRangeMarkedInfiniteSupSemigroup D p hp t ht F).1 u‖≤2*((16*(∑i∈D,p i))*t)^2:=by
    apply le_of_tendsto HH
    apply Eventually.of_forall
    intro n
    change ‖asepFiniteRangeMarkedBoundedFiniteSemigroup D p hp (asepFiniteRangeArrowSquareCutoff n) t F.1 u‖≤_
    rw [asepFiniteRangeMarkedBoundedFiniteSemigroupApply]
    have hF:(F.1:(ASEPFiniteRangeMarkedObservable D))=fun z=>if z∈A then 1 else 0:=by funext z;rw [asepFiniteRangeMarkedSetIndicatorApply]
    rw [hF]
    have hs:asepFiniteRangeMarkedSupport D {x} (fun z=>if z∈A then 1 else 0):=by
      intro η ξ c h
      have he:(η,c)∈A↔(ξ,c)∈A:=by
        change (u.2 i<c i∧(_∨η x≠_))↔(u.2 i<c i∧(_∨ξ x≠_))
        rw [h x (Finset.mem_singleton_self _)]
      simp only [he]
    have hM:∀z:(ASEPFiniteRangeMarkedState D),‖(if z∈A then (1:ℂ) else 0)‖≤1:=by intro z;split_ifs <;> simp
    have H:=asepFiniteRangeMarkedSmallSupportPoissonTaylorError D p hp (asepFiniteRangeArrowSquareCutoff n) {x} (by simp) (fun z=>if z∈A then 1 else 0) hs 1 hM t ht hsmall u
    have h0:u∉A:=by simp [A,asepFiniteRangeMarkedJumpMismatchEvent]
    rw [if_neg h0,asepFiniteRangeMarkedJumpMismatchGeneratorZero D p _ i x u,mul_zero,sub_zero,sub_zero] at H
    simpa using H
  rw [asepFiniteRangeMarkedTransitionCylinder D p hp t ht u A hA]
  exact ENNReal.ofReal_le_ofReal ((Complex.re_le_norm _).trans he)

#print axioms asepFiniteRangeMarkedJumpMismatchCylinder
#print axioms asepFiniteRangeMarkedArrowNotMismatch
#print axioms asepFiniteRangeMarkedJumpMismatchGeneratorZero
#print axioms asepFiniteRangeMarkedTransitionJumpMismatchBound
end
end ASEPTwoPin
