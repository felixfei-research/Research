import ASEPFiniteRangeActualConditionalTaggedKVPositiveCovariance
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

abbrev ASEPFiniteRangeCountRegister (D:Finset Site):= {z:Site // z∈D}→ℕ
abbrev ASEPFiniteRangeMarkedState (D:Finset Site):=ActualPalmConfig×ASEPFiniteRangeCountRegister D
abbrev ASEPFiniteRangeMarkedObservable (D:Finset Site):=ASEPFiniteRangeMarkedState D→ℂ

def asepFiniteRangeCountIncrement (D:Finset Site) (z:Site) (c:ASEPFiniteRangeCountRegister D):ASEPFiniteRangeCountRegister D:=
  if h:z∈D then Function.update c ⟨z,h⟩ (c ⟨z,h⟩+1) else c

def asepFiniteRangeMarkedMoved (D:Finset Site) (a:ASEPFiniteRangeArrowMark) (u:ASEPFiniteRangeMarkedState D):ASEPFiniteRangeMarkedState D:=
  (u.1∘asepFiniteRangeArrowPermutation a,match a.2 with | none=>asepFiniteRangeCountIncrement D a.1 u.2 | some _=>u.2)

def asepFiniteRangeMarkedArrowUpdate (D:Finset Site) (a:ASEPFiniteRangeArrowMark) (u:ASEPFiniteRangeMarkedState D):ASEPFiniteRangeMarkedState D:=
  if asepFiniteRangeArrowGate a u.1 then asepFiniteRangeMarkedMoved D a u else u

theorem asepFiniteRangeMarkedArrowEnvironment (D:Finset Site) (a:ASEPFiniteRangeArrowMark) (u:ASEPFiniteRangeMarkedState D):
    (asepFiniteRangeMarkedArrowUpdate D a u).1=asepFiniteRangeArrowUpdate a u.1:=by
  unfold asepFiniteRangeMarkedArrowUpdate asepFiniteRangeArrowUpdate asepFiniteRangeMarkedMoved
  split_ifs <;> rfl

theorem asepFiniteRangeMarkedArrowCount (D:Finset Site) (a:ASEPFiniteRangeArrowMark) (u:ASEPFiniteRangeMarkedState D) (i:{z:Site // z∈D}):
    (asepFiniteRangeMarkedArrowUpdate D a u).2 i=u.2 i+if a.2=none∧a.1=i.val∧asepFiniteRangeArrowGate a u.1=true then 1 else 0:=by
  rcases a with ⟨j,x⟩
  cases x with
  | none=>
    unfold asepFiniteRangeMarkedArrowUpdate asepFiniteRangeMarkedMoved asepFiniteRangeCountIncrement
    by_cases h:j=i.val
    · subst j
      simp only [i.2,dite_true,Function.update_self,true_and]
      split_ifs <;> simp_all
    · simp only [h,false_and,and_false,if_false,add_zero]
      split_ifs with hgate hj
      · have he: (⟨j,hj⟩:{z:Site // z∈D})≠i:=fun H=>h (congrArg Subtype.val H)
        simp [Function.update_of_ne he.symm]
      · rfl
      · rfl
  | some x=>
    unfold asepFiniteRangeMarkedArrowUpdate asepFiniteRangeMarkedMoved
    split_ifs <;> simp_all

def asepFiniteRangeMarkedSupport (D V:Finset Site) (F:ASEPFiniteRangeMarkedObservable D):Prop:=
  ∀η ξ:ActualPalmConfig,∀c:ASEPFiniteRangeCountRegister D,(∀x∈V,η x=ξ x)→F (η,c)=F (ξ,c)

def asepFiniteRangeMarkedBranch (D:Finset Site) (a:ASEPFiniteRangeArrowMark) (moved:Bool) (F:ASEPFiniteRangeMarkedObservable D):ASEPFiniteRangeMarkedObservable D:=
  fun u=>if asepFiniteRangeArrowGate a u.1 then F (if moved then asepFiniteRangeMarkedMoved D a u else u) else 0

theorem asepFiniteRangeMarkedBranchDifference (D:Finset Site) (a:ASEPFiniteRangeArrowMark) (F:ASEPFiniteRangeMarkedObservable D) (u:ASEPFiniteRangeMarkedState D):
    F (asepFiniteRangeMarkedArrowUpdate D a u)-F u=asepFiniteRangeMarkedBranch D a true F u-asepFiniteRangeMarkedBranch D a false F u:=by
  unfold asepFiniteRangeMarkedArrowUpdate asepFiniteRangeMarkedBranch
  split_ifs <;> simp_all

theorem asepFiniteRangeMarkedBranchSupport (D V:Finset Site) (a:ASEPFiniteRangeArrowMark) (F:ASEPFiniteRangeMarkedObservable D)
    (hF:asepFiniteRangeMarkedSupport D V F) (moved:Bool):
    asepFiniteRangeMarkedSupport D (asepFiniteRangeArrowBranchSupport V a moved) (asepFiniteRangeMarkedBranch D a moved F):=by
  intro η ξ c hη
  unfold asepFiniteRangeMarkedBranch
  rw [asepFiniteRangeArrowGateSupportCongr a η ξ (fun x hx=>hη x (Finset.mem_union_right _ hx))]
  by_cases hg:asepFiniteRangeArrowGate a ξ=true
  · simp only [if_pos hg]
    cases moved
    · exact hF η ξ c (fun x hx=>hη x (Finset.mem_union_left _ hx))
    · unfold asepFiniteRangeMarkedMoved
      apply hF
      intro x hx
      exact hη (asepFiniteRangeArrowPermutation a x) (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩))
  · simp [hg]

theorem asepFiniteRangeMarkedBranchBound (D:Finset Site) (a:ASEPFiniteRangeArrowMark) (F:ASEPFiniteRangeMarkedObservable D) (M:ℝ)
    (hM:∀u,‖F u‖≤M) (moved:Bool) (u:ASEPFiniteRangeMarkedState D):
    ‖asepFiniteRangeMarkedBranch D a moved F u‖≤M:=by
  unfold asepFiniteRangeMarkedBranch
  by_cases h:asepFiniteRangeArrowGate a u.1=true
  · rw [if_pos h];exact hM _
  · rw [if_neg h,norm_zero];exact (norm_nonneg (F u)).trans (hM u)

#print axioms asepFiniteRangeMarkedArrowEnvironment
#print axioms asepFiniteRangeMarkedArrowCount
#print axioms asepFiniteRangeMarkedBranchDifference
#print axioms asepFiniteRangeMarkedBranchSupport
#print axioms asepFiniteRangeMarkedBranchBound
end
end ASEPTwoPin
