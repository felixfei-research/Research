import AABRepairSpend
import AABRepairTail

open SimpleGraph Set
namespace AABRepair

theorem good_unseen_connected {n : ℕ} [Nonempty (Fin n)] (U : SimpleGraph (Fin n))
    {δ : ℝ} (hδ : 0<δ) (good : goodStart δ U) : U.Connected := by
  classical
  constructor
  intro u v
  by_contra h
  let b (x) : Bool := decide (U.Reachable u x)
  have h₁ : u ∈ leftSide b := by simp [leftSide,b]
  have h₂ : v ∈ rightSide b := by simp [rightSide,b,h]
  have hz : unseenCut U b = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have he := Finset.mem_filter.mp hp
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp he.1
    have hh₁ : U.Reachable u p.1 := by simpa [leftSide,b] using hl
    have hh₂ : ¬U.Reachable u p.2 := by simpa [rightSide,b] using hr
    exact hh₂ (hh₁.trans he.2.reachable)
  have hl : (0:ℝ)<(leftSide b).card := by exact_mod_cast Finset.card_pos.mpr ⟨u,h₁⟩
  have hr : (0:ℝ)<(rightSide b).card := by exact_mod_cast Finset.card_pos.mpr ⟨v,h₂⟩
  have hh := good b
  rw [hz,Finset.card_empty,Nat.cast_zero] at hh
  exact (not_lt_of_ge hh) (by positivity)

theorem any_stage_spend_bound {n : ℕ} [Nonempty (Fin n)] (A Later : SimpleGraph (Fin n))
    (orders : List (PaidOffer (Fin n))) (price : ℝ) (hp : 0≤price)
    (cheap : ∀ o∈orders, o.offer.cheap=true → o.cost≤price)
    {δ : ℝ} (hδ : 0<δ) (good : goodStart δ Later) :
    stageSpend Later A orders ≤ price*((components A:ℝ)-1) := by
  apply stage_cost_from_residual _ _ _ _ hp
  intro o ho
  cases h : o.offer.cheap
  · exact Or.inr ⟨rfl, good_unseen_connected Later hδ good⟩
  · exact Or.inl (cheap o ho h)

end AABRepair
