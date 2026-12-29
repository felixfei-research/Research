import ASEPActualPalmMarkedSmallSupportTaylor
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

def actualPalmMarkedJumpMismatchEvent (i:Fin 4) (x:Site) (u:ActualPalmMarkedState):Set ActualPalmMarkedState:=
  {z|u.2 i<z.2 i ∧ (actualPalmArrowGate (i,none) u.1≠true ∨ z.1 x≠u.1 (actualPalmArrowPermutation (i,none) x))}

theorem actualPalmMarkedJumpMismatchCylinder (i:Fin 4) (x:Site) (u:ActualPalmMarkedState):
    ActualPalmMarkedCylinderSet (actualPalmMarkedJumpMismatchEvent i x u):=by
  refine ⟨{x},fun η ξ c h=>?_⟩
  change (u.2 i<c i ∧ (_ ∨ η x≠_))↔(u.2 i<c i∧(_ ∨ ξ x≠_))
  rw [h x (Finset.mem_singleton_self _)]

theorem actualPalmMarkedArrowNotMismatch (i:Fin 4) (x:Site) (u:ActualPalmMarkedState) (a:ActualPalmArrowMark):
    actualPalmMarkedArrowUpdate a u∉actualPalmMarkedJumpMismatchEvent i x u:=by
  intro h
  change u.2 i<(actualPalmMarkedArrowUpdate a u).2 i∧
    (actualPalmArrowGate (i,none) u.1≠true∨(actualPalmMarkedArrowUpdate a u).1 x≠u.1 (actualPalmArrowPermutation (i,none) x)) at h
  have hcount:=h.1
  rw [actualPalmMarkedArrowCount] at hcount
  by_cases ha:a.2=none∧a.1=i∧actualPalmArrowGate a u.1=true
  · have hae:a=(i,none):=Prod.ext ha.2.1 ha.1
    subst a
    have hg:=ha.2.2
    have he:actualPalmMarkedArrowUpdate (i,none) u=actualPalmMarkedMoved (i,none) u:=by simp [actualPalmMarkedArrowUpdate,hg]
    rw [he] at h
    rcases h.2 with hh|hh
    · exact hh hg
    · exact hh rfl
  · simp [ha] at hcount

theorem actualPalmMarkedJumpMismatchGeneratorZero (p:Fin 4→ℝ) (S:Fin 4→Finset Site)
    (i:Fin 4) (x:Site) (u:ActualPalmMarkedState):
    actualPalmMarkedGeneratorLinear p S (fun z=>if z∈actualPalmMarkedJumpMismatchEvent i x u then 1 else 0) u=0:=by
  change actualPalmMarkedFiniteGenerator p S (fun z=>if z∈actualPalmMarkedJumpMismatchEvent i x u then 1 else 0) u=0
  have h:u∉actualPalmMarkedJumpMismatchEvent i x u:=by simp [actualPalmMarkedJumpMismatchEvent]
  unfold actualPalmMarkedFiniteGenerator actualPalmMarkedArrowSum
  simp_rw [if_neg (actualPalmMarkedArrowNotMismatch i x u _)]
  simp [h]

theorem actualPalmMarkedTransitionJumpMismatchBound (p:Fin 4→ℝ) (hp:∀i,0≤p i) (t:ℝ) (ht:0≤t)
    (hsmall:(16*(∑i:Fin 4,p i))*t≤1/2) (i:Fin 4) (x:Site) (u:ActualPalmMarkedState):
    actualPalmMarkedTransitionMeasure p hp t ht u (actualPalmMarkedJumpMismatchEvent i x u)≤
      ENNReal.ofReal (2*((16*(∑i:Fin 4,p i))*t)^2):=by
  let A:=actualPalmMarkedJumpMismatchEvent i x u
  have hA:=actualPalmMarkedJumpMismatchCylinder i x u
  let F:=actualPalmMarkedSetIndicator A hA
  let E:=actualPalmMarkedBoundedEval u
  have H:=(E.continuous.tendsto _).comp (actualPalmMarkedInfiniteSupStepLimit p hp t ht F)
  have HH:=H.norm
  have he:‖(actualPalmMarkedInfiniteSupSemigroup p hp t ht F).1 u‖≤2*((16*(∑i:Fin 4,p i))*t)^2:=by
    apply le_of_tendsto HH
    apply Eventually.of_forall
    intro n
    change ‖actualPalmMarkedBoundedFiniteSemigroup p hp (actualPalmArrowSquareCutoff n) t F.1 u‖≤_
    rw [actualPalmMarkedBoundedFiniteSemigroupApply]
    have hF:(F.1:ActualPalmMarkedObservable)=fun z=>if z∈A then 1 else 0:=by funext z;rw [actualPalmMarkedSetIndicatorApply]
    rw [hF]
    have hs:actualPalmMarkedSupport {x} (fun z=>if z∈A then 1 else 0):=by
      intro η ξ c h
      have he:(η,c)∈A↔(ξ,c)∈A:=by
        change (u.2 i<c i∧(_∨η x≠_))↔(u.2 i<c i∧(_∨ξ x≠_))
        rw [h x (Finset.mem_singleton_self _)]
      simp only [he]
    have hM:∀z:ActualPalmMarkedState,‖(if z∈A then (1:ℂ) else 0)‖≤1:=by intro z;split_ifs <;> simp
    have H:=actualPalmMarkedSmallSupportPoissonTaylorError p hp (actualPalmArrowSquareCutoff n) {x} (by simp) (fun z=>if z∈A then 1 else 0) hs 1 hM t ht hsmall u
    have h0:u∉A:=by simp [A,actualPalmMarkedJumpMismatchEvent]
    rw [if_neg h0,actualPalmMarkedJumpMismatchGeneratorZero p _ i x u,mul_zero,sub_zero,sub_zero] at H
    simpa using H
  rw [actualPalmMarkedTransitionCylinder p hp t ht u A hA]
  exact ENNReal.ofReal_le_ofReal ((Complex.re_le_norm _).trans he)

#print axioms actualPalmMarkedJumpMismatchCylinder
#print axioms actualPalmMarkedArrowNotMismatch
#print axioms actualPalmMarkedJumpMismatchGeneratorZero
#print axioms actualPalmMarkedTransitionJumpMismatchBound
end
end ASEPTwoPin
