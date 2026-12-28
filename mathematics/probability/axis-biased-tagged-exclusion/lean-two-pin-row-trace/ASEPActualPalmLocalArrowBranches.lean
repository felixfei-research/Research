import ASEPActualPalmCutoffLimitFirstJump
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

abbrev ActualPalmObservable:=(Site→Bool)→ℂ

def actualPalmObservableSupport (V:Finset Site) (F:ActualPalmObservable):Prop:=
  ∀η ξ:Site→Bool,(∀x∈V,η x=ξ x)→F η=F ξ

def actualPalmBulkGate (z x:Site) (η:Site→Bool):Bool:=
  if x=0∨x= -z then false else η (squeezeSite x) && !(η (squeezeSite (x+z)))

def actualPalmTagGate (j:TaggedShiftKind) (η:Site→Bool):Bool:= !(η (squeezeSite (actualPalmDirection j)))

def actualPalmArrowGate (a:ActualPalmArrowMark) (η:Site→Bool):Bool:=
  match a.2 with
  | none=>actualPalmTagGate (actualNearestTagKind a.1) η
  | some x=>actualPalmBulkGate (actualPalmDirection (actualNearestTagKind a.1)) x η

def actualPalmArrowPermutation (a:ActualPalmArrowMark):Site≃Site:=
  match a.2 with
  | none=>actualPalmSiteEquiv (actualNearestTagKind a.1)
  | some x=>Equiv.swap (squeezeSite x) (squeezeSite (x+actualPalmDirection (actualNearestTagKind a.1)))

def actualPalmArrowGateSupport (a:ActualPalmArrowMark):Finset Site:=
  match a.2 with
  | none=>{squeezeSite (actualPalmDirection (actualNearestTagKind a.1))}
  | some x=>{squeezeSite x,squeezeSite (x+actualPalmDirection (actualNearestTagKind a.1))}

def actualPalmArrowBranch (a:ActualPalmArrowMark) (moved:Bool) (F:ActualPalmObservable):ActualPalmObservable:=
  fun η=>if actualPalmArrowGate a η then F (if moved then η∘actualPalmArrowPermutation a else η) else 0

theorem actualPalmArrowBranchDifference (a:ActualPalmArrowMark) (F:ActualPalmObservable) (η:Site→Bool):
    F (actualPalmArrowUpdate a η)-F η=actualPalmArrowBranch a true F η-actualPalmArrowBranch a false F η:=by
  rcases a with ⟨i,x⟩
  cases x with
  | none=>
    unfold actualPalmArrowUpdate actualPalmArrowBranch actualPalmArrowGate actualPalmTagGate actualPalmArrowPermutation
    dsimp only
    cases h:η (squeezeSite (actualPalmDirection (actualNearestTagKind i))) <;> simp [h]
  | some x=>
    unfold actualPalmArrowUpdate actualPalmArrowBranch actualPalmArrowGate actualPalmBulkGate actualPalmArrowPermutation
    dsimp only
    by_cases hx:x=0∨x= -actualPalmDirection (actualNearestTagKind i)
    · simp [hx]
    · simp only [if_neg hx]
      cases h1:η (squeezeSite x) <;> cases h2:η (squeezeSite (x+actualPalmDirection (actualNearestTagKind i))) <;> simp [h1,h2]

theorem actualPalmArrowGateSupportCongr (a:ActualPalmArrowMark) (η ξ:Site→Bool)
    (h:∀x∈actualPalmArrowGateSupport a,η x=ξ x):
    actualPalmArrowGate a η=actualPalmArrowGate a ξ:=by
  rcases a with ⟨i,x⟩
  cases x with
  | none=>
    unfold actualPalmArrowGate actualPalmTagGate
    dsimp only
    rw [h _ (by simp [actualPalmArrowGateSupport])]
  | some x=>
    unfold actualPalmArrowGate actualPalmBulkGate
    dsimp only
    rw [h (squeezeSite x) (by simp [actualPalmArrowGateSupport]),h (squeezeSite (x+actualPalmDirection (actualNearestTagKind i))) (by simp [actualPalmArrowGateSupport])]

theorem actualPalmArrowGateSupportCard (a:ActualPalmArrowMark): (actualPalmArrowGateSupport a).card≤2:=by
  rcases a with ⟨i,x⟩
  cases x with
  | none=>simp [actualPalmArrowGateSupport]
  | some x=>
    unfold actualPalmArrowGateSupport
    dsimp only
    exact (Finset.card_insert_le _ _).trans (by simp)

def actualPalmArrowBranchSupport (V:Finset Site) (a:ActualPalmArrowMark) (moved:Bool):Finset Site:=
  (if moved then V.map (actualPalmArrowPermutation a).toEmbedding else V)∪actualPalmArrowGateSupport a

theorem actualPalmArrowBranchSupportCard (V:Finset Site) (a:ActualPalmArrowMark) (moved:Bool):
    (actualPalmArrowBranchSupport V a moved).card≤V.card+2:=by
  unfold actualPalmArrowBranchSupport
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add _ (actualPalmArrowGateSupportCard a)
  cases moved <;> simp

theorem actualPalmArrowBranchSupportCorrect (V:Finset Site) (a:ActualPalmArrowMark) (F:ActualPalmObservable)
    (hF:actualPalmObservableSupport V F) (moved:Bool):
    actualPalmObservableSupport (actualPalmArrowBranchSupport V a moved) (actualPalmArrowBranch a moved F):=by
  intro η ξ hη
  unfold actualPalmArrowBranch
  rw [actualPalmArrowGateSupportCongr a η ξ (fun x hx=>hη x (Finset.mem_union_right _ hx))]
  by_cases hg:actualPalmArrowGate a ξ = true
  · simp only [if_pos hg]
    cases moved
    · exact hF η ξ (fun x hx=>hη x (Finset.mem_union_left _ hx))
    · apply hF
      intro x hx
      exact hη (actualPalmArrowPermutation a x) (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩))
  · simp [hg]

theorem actualPalmArrowBranchBound (a:ActualPalmArrowMark) (F:ActualPalmObservable) (M:ℝ)
    (hM:∀η,‖F η‖≤M) (moved:Bool) (η:Site→Bool):
    ‖actualPalmArrowBranch a moved F η‖≤M:=by
  unfold actualPalmArrowBranch
  by_cases hg:actualPalmArrowGate a η = true
  · rw [if_pos hg]; exact hM _
  · rw [if_neg hg,norm_zero]; exact (norm_nonneg (F η)).trans (hM η)

#print axioms actualPalmArrowBranchDifference
#print axioms actualPalmArrowBranchSupportCorrect
#print axioms actualPalmArrowBranchSupportCard
#print axioms actualPalmArrowBranchBound
end
end ASEPTwoPin
