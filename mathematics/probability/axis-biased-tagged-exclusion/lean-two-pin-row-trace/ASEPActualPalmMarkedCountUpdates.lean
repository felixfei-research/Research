import ASEPActualPalmRealTimeMarkovHistory
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

abbrev ActualPalmCountRegister:=Fin 4→ℕ
abbrev ActualPalmMarkedState:=ActualPalmConfig×ActualPalmCountRegister
abbrev ActualPalmMarkedObservable:=ActualPalmMarkedState→ℂ

def actualPalmCountIncrement (i:Fin 4) (c:ActualPalmCountRegister):ActualPalmCountRegister:=
  Function.update c i (c i+1)

def actualPalmMarkedMoved (a:ActualPalmArrowMark) (u:ActualPalmMarkedState):ActualPalmMarkedState:=
  (u.1∘actualPalmArrowPermutation a,match a.2 with | none=>actualPalmCountIncrement a.1 u.2 | some _=>u.2)

def actualPalmMarkedArrowUpdate (a:ActualPalmArrowMark) (u:ActualPalmMarkedState):ActualPalmMarkedState:=
  if actualPalmArrowGate a u.1 then actualPalmMarkedMoved a u else u

theorem actualPalmMarkedArrowEnvironment (a:ActualPalmArrowMark) (u:ActualPalmMarkedState):
    (actualPalmMarkedArrowUpdate a u).1=actualPalmArrowUpdate a u.1:=by
  rcases a with ⟨i,x⟩
  cases x with
  | none=>
    unfold actualPalmMarkedArrowUpdate actualPalmMarkedMoved actualPalmArrowUpdate actualPalmArrowGate actualPalmTagGate actualPalmArrowPermutation
    dsimp only
    cases h:u.1 (squeezeSite (actualPalmDirection (actualNearestTagKind i))) <;> simp [h]
  | some x=>
    unfold actualPalmMarkedArrowUpdate actualPalmMarkedMoved actualPalmArrowUpdate actualPalmArrowGate actualPalmBulkGate actualPalmArrowPermutation
    dsimp only
    split_ifs <;> simp_all

theorem actualPalmMarkedArrowCount (a:ActualPalmArrowMark) (u:ActualPalmMarkedState) (i:Fin 4):
    (actualPalmMarkedArrowUpdate a u).2 i=u.2 i+if a.2=none∧a.1=i∧actualPalmArrowGate a u.1=true then 1 else 0:=by
  rcases a with ⟨j,x⟩
  cases x with
  | none=>
    unfold actualPalmMarkedArrowUpdate actualPalmMarkedMoved actualPalmCountIncrement
    by_cases h:j=i
    · subst j
      simp
      split_ifs <;> simp_all
    · have hi:i≠j:=Ne.symm h
      simp [h]
      split_ifs <;> simp_all
  | some x=>
    unfold actualPalmMarkedArrowUpdate actualPalmMarkedMoved
    split_ifs <;> simp_all

def actualPalmMarkedSupport (V:Finset Site) (F:ActualPalmMarkedObservable):Prop:=
  ∀η ξ:ActualPalmConfig,∀c:ActualPalmCountRegister,(∀x∈V,η x=ξ x)→F (η,c)=F (ξ,c)

def actualPalmMarkedBranch (a:ActualPalmArrowMark) (moved:Bool) (F:ActualPalmMarkedObservable):ActualPalmMarkedObservable:=
  fun u=>if actualPalmArrowGate a u.1 then F (if moved then actualPalmMarkedMoved a u else u) else 0

theorem actualPalmMarkedBranchDifference (a:ActualPalmArrowMark) (F:ActualPalmMarkedObservable) (u:ActualPalmMarkedState):
    F (actualPalmMarkedArrowUpdate a u)-F u=actualPalmMarkedBranch a true F u-actualPalmMarkedBranch a false F u:=by
  unfold actualPalmMarkedArrowUpdate actualPalmMarkedBranch
  split_ifs <;> simp_all

theorem actualPalmMarkedBranchSupport (V:Finset Site) (a:ActualPalmArrowMark) (F:ActualPalmMarkedObservable)
    (hF:actualPalmMarkedSupport V F) (moved:Bool):
    actualPalmMarkedSupport (actualPalmArrowBranchSupport V a moved) (actualPalmMarkedBranch a moved F):=by
  intro η ξ c hη
  unfold actualPalmMarkedBranch
  rw [actualPalmArrowGateSupportCongr a η ξ (fun x hx=>hη x (Finset.mem_union_right _ hx))]
  by_cases hg:actualPalmArrowGate a ξ=true
  · simp only [if_pos hg]
    cases moved
    · exact hF η ξ c (fun x hx=>hη x (Finset.mem_union_left _ hx))
    · unfold actualPalmMarkedMoved
      apply hF
      intro x hx
      exact hη (actualPalmArrowPermutation a x) (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩))
  · simp [hg]

theorem actualPalmMarkedBranchBound (a:ActualPalmArrowMark) (F:ActualPalmMarkedObservable) (M:ℝ)
    (hM:∀u,‖F u‖≤M) (moved:Bool) (u:ActualPalmMarkedState):
    ‖actualPalmMarkedBranch a moved F u‖≤M:=by
  unfold actualPalmMarkedBranch
  by_cases h:actualPalmArrowGate a u.1=true
  · rw [if_pos h];exact hM _
  · rw [if_neg h,norm_zero];exact (norm_nonneg (F u)).trans (hM u)

theorem actualPalmMarkedBulkOutsideSupport (V:Finset Site) (F:ActualPalmMarkedObservable) (hF:actualPalmMarkedSupport V F)
    (i:Fin 4) (x:Site) (hx:x∉actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))) (u:ActualPalmMarkedState):
    F (actualPalmMarkedArrowUpdate (i,some x) u)-F u=0:=by
  let G:ActualPalmObservable:=fun η=>F (η,u.2)
  have hG:actualPalmObservableSupport V G:=fun η ξ h=>hF η ξ u.2 h
  have he:actualPalmMarkedArrowUpdate (i,some x) u=(actualPalmArrowUpdate (i,some x) u.1,u.2):=by
    apply Prod.ext
    · exact actualPalmMarkedArrowEnvironment _ _
    · unfold actualPalmMarkedArrowUpdate actualPalmMarkedMoved
      split_ifs <;> rfl
  rw [he]
  exact actualPalmBulkArrowOutsideSupport V G hG i x hx u.1

#print axioms actualPalmMarkedArrowEnvironment
#print axioms actualPalmMarkedArrowCount
#print axioms actualPalmMarkedBranchDifference
#print axioms actualPalmMarkedBranchSupport
#print axioms actualPalmMarkedBranchBound
#print axioms actualPalmMarkedBulkOutsideSupport
end
end ASEPTwoPin
