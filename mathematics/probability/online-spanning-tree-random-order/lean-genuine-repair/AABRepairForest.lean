import AABRepairPlan
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open SimpleGraph
namespace AABRepair

variable {V : Type*}

theorem singletonEdge_symm (x y : V) : singletonEdge x y = singletonEdge y x := by
  unfold singletonEdge
  rw [Sym2.eq_swap]

theorem single_route_classification (A : SimpleGraph V) {x y u v : V}
    (hxy : ¬A.Reachable x y) (h : (A ⊔ singletonEdge x y).Reachable u v) :
    A.Reachable u v ∨ (A.Reachable u x ∧ A.Reachable y v) ∨
      (A.Reachable u y ∧ A.Reachable x v) := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Or.inl .rfl
  | @tail w z _ he ih =>
    change A.Adj w z ∨ (singletonEdge x y).Adj w z at he
    rcases he with ha|ha
    · rcases ih with hu | ⟨hu,hv⟩ | ⟨hu,hv⟩
      · exact Or.inl (hu.trans ha.reachable)
      · exact Or.inr (Or.inl ⟨hu,hv.trans ha.reachable⟩)
      · exact Or.inr (Or.inr ⟨hu,hv.trans ha.reachable⟩)
    · rcases singletonEdge_adj ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · rcases ih with hh | ⟨hh,hi⟩ | ⟨hh,_⟩
        · exact Or.inr (Or.inl ⟨hh,.rfl⟩)
        · exact False.elim (hxy hi.symm)
        · exact Or.inl hh
      · rcases ih with hh | ⟨hh,_⟩ | ⟨hh,hi⟩
        · exact Or.inr (Or.inr ⟨hh,.rfl⟩)
        · exact Or.inl hh
        · exact False.elim (hxy hi)

theorem single_intercomponent_forest {A : SimpleGraph V} (hA : A.IsAcyclic)
    {x y : V} (hxy : ¬A.Reachable x y) :
    (A ⊔ singletonEdge x y).IsAcyclic := by
  classical
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v huv
  change A.Adj u v ∨ (singletonEdge x y).Adj u v at huv
  apply isBridge_iff.mpr
  constructor
  · exact huv
  · rcases huv with ha | ha
    · let B := A \ singletonEdge u v
      have hsub : B ≤ A := sdiff_le
      have hBxy : ¬B.Reachable x y := fun h => hxy (h.mono hsub)
      have oldBridge := (isAcyclic_iff_forall_adj_isBridge.mp hA) ha
      have hBuv : ¬B.Reachable u v := (isBridge_iff.mp oldBridge).2
      intro h
      have hle : ((A ⊔ singletonEdge x y) \ singletonEdge u v) ≤ B ⊔ singletonEdge x y := by
        intro a b hab
        change (A.Adj a b ∨ (singletonEdge x y).Adj a b) ∧
          ¬(singletonEdge u v).Adj a b at hab
        change (A.Adj a b ∧ ¬(singletonEdge u v).Adj a b) ∨ (singletonEdge x y).Adj a b
        exact hab.1.elim (fun h => Or.inl ⟨h,hab.2⟩) Or.inr
      rcases single_route_classification B hBxy (h.mono hle) with h | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact hBuv h
      · exact hxy ((h₁.mono hsub).symm.trans (ha.reachable.trans (h₂.mono hsub).symm))
      · exact hxy ((h₂.mono hsub).trans (ha.reachable.symm.trans (h₁.mono hsub)))
    · have hle : ((A ⊔ singletonEdge u v) \ singletonEdge u v) ≤ A := by
        intro a b hab
        change (A.Adj a b ∨ (singletonEdge u v).Adj a b) ∧
          ¬(singletonEdge u v).Adj a b at hab
        exact hab.1.resolve_right hab.2
      rcases singletonEdge_adj ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact fun h => hxy (h.mono hle)
      · nth_rw 1 [singletonEdge_symm] at hle
        exact fun h => hxy (h.mono hle).symm

theorem stage_forest (Later A : SimpleGraph V) (l : List (Offer V)) (h : A.IsAcyclic) :
    (runStage Later A l).IsAcyclic := by
  classical
  induction l generalizing A with
  | nil => exact h
  | cons o rest ih =>
    rw [runStage]
    apply ih
    unfold step
    split
    · rename_i hstep
      exact single_intercomponent_forest h hstep.1
    · exact h

theorem finished_tree {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    {n J : ℕ} {η q : ℝ}
    (T : GenuineRepair μ n J η q) (ω : Ω) (h : (T.A 0 ω).IsAcyclic) :
    (runStage ⊥ (T.A J ω) ((T.endOrder ω).map PaidOffer.offer)).IsTree := by
  refine ⟨finished_spans T ω,stage_forest _ _ _ ?_⟩
  have hf (j) (hj:j≤J) : (T.A j ω).IsAcyclic := by
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [T.physical j (by omega) ω]
      exact stage_forest _ _ _ (ih (by omega))
  exact hf J le_rfl

end AABRepair
