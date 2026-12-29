import ASEPFiniteRangeFiniteSubdivision
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

abbrev ASEPFiniteRangeArrowMark:=Site×Option Site
def asepFiniteRangeArrowGate (a:ASEPFiniteRangeArrowMark) (η:Site→Bool):Bool:=
  match a.2 with
  | none=>!(η (squeezeSite a.1))
  | some x=>actualPalmBulkGate (a.1) x η

def asepFiniteRangeArrowPermutation (a:ASEPFiniteRangeArrowMark):Site≃Site:=
  match a.2 with
  | none=>asepFiniteRangePalmEquiv a.1
  | some x=>Equiv.swap (squeezeSite x) (squeezeSite (x+a.1))

def asepFiniteRangeArrowUpdate (a:ASEPFiniteRangeArrowMark) (η:Site→Bool):Site→Bool:=
  if asepFiniteRangeArrowGate a η then η∘asepFiniteRangeArrowPermutation a else η

def asepFiniteRangeArrowGateSupport (a:ASEPFiniteRangeArrowMark):Finset Site:=
  match a.2 with
  | none=>{squeezeSite (a.1)}
  | some x=>{squeezeSite x,squeezeSite (x+a.1)}

def asepFiniteRangeArrowBranch (a:ASEPFiniteRangeArrowMark) (moved:Bool) (F:ActualPalmObservable):ActualPalmObservable:=
  fun η=>if asepFiniteRangeArrowGate a η then F (if moved then η∘asepFiniteRangeArrowPermutation a else η) else 0

theorem asepFiniteRangeArrowBranchDifference (a:ASEPFiniteRangeArrowMark) (F:ActualPalmObservable) (η:Site→Bool):
    F (asepFiniteRangeArrowUpdate a η)-F η=asepFiniteRangeArrowBranch a true F η-asepFiniteRangeArrowBranch a false F η:=by
  unfold asepFiniteRangeArrowUpdate asepFiniteRangeArrowBranch
  by_cases h:asepFiniteRangeArrowGate a η=true <;> simp [h]
theorem asepFiniteRangeArrowGateSupportCongr (a:ASEPFiniteRangeArrowMark) (η ξ:Site→Bool)
    (h:∀x∈asepFiniteRangeArrowGateSupport a,η x=ξ x):
    asepFiniteRangeArrowGate a η=asepFiniteRangeArrowGate a ξ:=by
  rcases a with ⟨i,x⟩
  cases x with
  | none=>
    unfold asepFiniteRangeArrowGate
    dsimp only
    rw [h _ (by simp [asepFiniteRangeArrowGateSupport])]
  | some x=>
    unfold asepFiniteRangeArrowGate actualPalmBulkGate
    dsimp only
    rw [h (squeezeSite x) (by simp [asepFiniteRangeArrowGateSupport]),h (squeezeSite (x+i)) (by simp [asepFiniteRangeArrowGateSupport])]

theorem asepFiniteRangeArrowGateSupportCard (a:ASEPFiniteRangeArrowMark): (asepFiniteRangeArrowGateSupport a).card≤2:=by
  rcases a with ⟨i,x⟩
  cases x with
  | none=>simp [asepFiniteRangeArrowGateSupport]
  | some x=>
    unfold asepFiniteRangeArrowGateSupport
    dsimp only
    exact (Finset.card_insert_le _ _).trans (by simp)

def asepFiniteRangeArrowBranchSupport (V:Finset Site) (a:ASEPFiniteRangeArrowMark) (moved:Bool):Finset Site:=
  (if moved then V.map (asepFiniteRangeArrowPermutation a).toEmbedding else V)∪asepFiniteRangeArrowGateSupport a

theorem asepFiniteRangeArrowBranchSupportCard (V:Finset Site) (a:ASEPFiniteRangeArrowMark) (moved:Bool):
    (asepFiniteRangeArrowBranchSupport V a moved).card≤V.card+2:=by
  unfold asepFiniteRangeArrowBranchSupport
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add _ (asepFiniteRangeArrowGateSupportCard a)
  cases moved <;> simp

theorem asepFiniteRangeArrowBranchSupportCorrect (V:Finset Site) (a:ASEPFiniteRangeArrowMark) (F:ActualPalmObservable)
    (hF:actualPalmObservableSupport V F) (moved:Bool):
    actualPalmObservableSupport (asepFiniteRangeArrowBranchSupport V a moved) (asepFiniteRangeArrowBranch a moved F):=by
  intro η ξ hη
  unfold asepFiniteRangeArrowBranch
  rw [asepFiniteRangeArrowGateSupportCongr a η ξ (fun x hx=>hη x (Finset.mem_union_right _ hx))]
  by_cases hg:asepFiniteRangeArrowGate a ξ = true
  · simp only [if_pos hg]
    cases moved
    · exact hF η ξ (fun x hx=>hη x (Finset.mem_union_left _ hx))
    · apply hF
      intro x hx
      exact hη (asepFiniteRangeArrowPermutation a x) (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x,hx,rfl⟩))
  · simp [hg]

theorem asepFiniteRangeArrowBranchBound (a:ASEPFiniteRangeArrowMark) (F:ActualPalmObservable) (M:ℝ)
    (hM:∀η,‖F η‖≤M) (moved:Bool) (η:Site→Bool):
    ‖asepFiniteRangeArrowBranch a moved F η‖≤M:=by
  unfold asepFiniteRangeArrowBranch
  by_cases hg:asepFiniteRangeArrowGate a η = true
  · rw [if_pos hg]; exact hM _
  · rw [if_neg hg,norm_zero]; exact (norm_nonneg (F η)).trans (hM η)

#print axioms asepFiniteRangeArrowBranchDifference
#print axioms asepFiniteRangeArrowBranchSupportCorrect
#print axioms asepFiniteRangeArrowBranchSupportCard
#print axioms asepFiniteRangeArrowBranchBound
end
end ASEPTwoPin
