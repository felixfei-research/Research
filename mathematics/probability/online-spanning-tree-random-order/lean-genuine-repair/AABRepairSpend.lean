import AABRepairComponents
import AABRepairBudget

open SimpleGraph
namespace AABRepair

variable {V : Type*} [Finite V]

noncomputable def components (A : SimpleGraph V) : ℕ := Nat.card A.ConnectedComponent

theorem components_positive [Nonempty V] (A : SimpleGraph V) : 0<components A := by
  letI : Nonempty A.ConnectedComponent := (inferInstance : Nonempty V).map A.connectedComponentMk
  exact Nat.card_pos

theorem components_monotone {A B : SimpleGraph V} (h : A ≤ B) :
    components B ≤ components A := by
  classical
  letI := Fintype.ofFinite A.ConnectedComponent
  letI := Fintype.ofFinite B.ConnectedComponent
  simpa only [components,Nat.card_eq_fintype_card] using
    Fintype.card_le_of_surjective _ (component_ofLE_surj h)

theorem components_strict {A B : SimpleGraph V} (h : A ≤ B) (u v : V)
    (h₀ : ¬A.Reachable u v) (h₁ : B.Reachable u v) : components B < components A := by
  classical
  letI := Fintype.ofFinite A.ConnectedComponent
  letI := Fintype.ofFinite B.ConnectedComponent
  let f := ConnectedComponent.map (SimpleGraph.Hom.ofLE h)
  have hinj : ¬Function.Injective f := by
    intro hi
    apply h₀
    apply ConnectedComponent.exact
    apply hi
    exact ConnectedComponent.sound h₁
  simpa only [components,Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_surjective_not_injective f (component_ofLE_surj h) hinj

structure PaidOffer (V : Type*) where
  offer : Offer V
  cost : ℝ

noncomputable def stageSpend (Later : SimpleGraph V) :
    SimpleGraph V → List (PaidOffer V) → ℝ
  | _, [] => 0
  | A, o::rest => by
    classical
    let U := Later ⊔ OfferGraph (rest.map PaidOffer.offer)
    let B := step A U o.offer
    exact (if ¬A.Reachable o.offer.x o.offer.y ∧
      (o.offer.cheap = true ∨ ¬(A⊔U).Connected) then o.cost else 0) +
      stageSpend Later B rest

theorem stage_cost_by_component_drop (Later A : SimpleGraph V) (l : List (PaidOffer V))
    (maxPrice : ℝ) (hmax : 0≤maxPrice)
    (hcost : ∀ o∈l, o.cost≤maxPrice ∨ (o.offer.cheap = false ∧ Later.Connected))
    : stageSpend Later A l ≤ maxPrice *
      ((components A:ℝ) - components (runStage Later A (l.map PaidOffer.offer))) := by
  classical
  induction l generalizing A with
  | nil => simp [stageSpend,runStage]
  | cons o rest ih =>
    let U := Later ⊔ OfferGraph (rest.map PaidOffer.offer)
    let B := step A U o.offer
    have hr := ih B (fun b hb => hcost b (List.mem_cons_of_mem _ hb))
    have hstep : stageSpend Later A (o::rest) =
        (if ¬A.Reachable o.offer.x o.offer.y ∧
          (o.offer.cheap = true ∨ ¬(A⊔U).Connected) then o.cost else 0) +
            stageSpend Later B rest := by rfl
    rw [hstep]
    change _ ≤ maxPrice * ((components A:ℝ) - components (runStage Later B (rest.map PaidOffer.offer)))
    split
    · rename_i hh
      have hchosen : o.cost ≤ maxPrice := by
        rcases hcost o (List.mem_cons_self) with h | ⟨hc,hl⟩
        · exact h
        · exfalso
          rcases hh.2 with h | h
          · simp_all
          · exact h (hl.mono (le_sup_left.trans le_sup_right))
      have hreach : B.Reachable o.offer.x o.offer.y := by
        change (step A U o.offer).Reachable _ _
        rw [step,if_pos hh]
        exact ⟨Walk.cons (show A.Adj _ _ ∨ o.offer.graph.Adj _ _ from Or.inr
          ((fromEdgeSet_adj _).mpr ⟨Set.mem_singleton _,o.offer.different⟩)) Walk.nil⟩
      have hdrop := components_strict (step_mono A U o.offer) _ _ hh.1 hreach
      change components B < components A at hdrop
      have hcast : (components B:ℝ)+1 ≤ components A := by
        exact_mod_cast (show components B+1 ≤ components A by omega)
      have hh' := mul_le_mul_of_nonneg_left hcast hmax
      linarith only [hr,hchosen,hh']
    · rename_i hh
      have hBA : B=A := by change step A U o.offer=A; rw [step,if_neg hh]
      rw [hBA] at hr ⊢
      simpa using hr

theorem stage_cost_from_residual [Nonempty V] (Later A : SimpleGraph V) (l : List (PaidOffer V))
    (maxPrice : ℝ) (hmax : 0≤maxPrice)
    (hcost : ∀ o∈l, o.cost≤maxPrice ∨ (o.offer.cheap = false ∧ Later.Connected)) :
    stageSpend Later A l ≤ maxPrice*((components A:ℝ)-1) := by
  refine (stage_cost_by_component_drop Later A l maxPrice hmax hcost).trans ?_
  apply mul_le_mul_of_nonneg_left _ hmax
  have hh : (1:ℝ)≤components (runStage Later A (l.map PaidOffer.offer)) := by
    exact_mod_cast (components_positive (runStage Later A (l.map PaidOffer.offer)))
  linarith

end AABRepair
