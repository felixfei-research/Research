import AABRepairEarlyPolicy
import AABActualShadowExpectation
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
attribute [local irreducible] actualVirtualReplay priorOffers
set_option maxHeartbeats 1300000

theorem nodup_list_sum_repair {E : Type*} (l : List E) [DecidableEq E] (hn : l.Nodup) (f : E → ℝ) :
    (l.map f).sum = ∑ e ∈ l.toFinset,f e := by
  induction l with
  | nil => simp
  | cons e rest ih =>
    obtain ⟨hm,hn⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons,List.sum_cons,List.toFinset_cons]
    rw [Finset.sum_insert (by simpa using hm),ih hn]

theorem actualEarly_markedCost_eq (K : ℕ) (M h : ℝ) (D : Decision n)
    (u : RepairTape n) (ht : ∀ e, 0 < (u e).1 ∧ (u e).1 ≤ 1)
    (hw : ∀ e, 0 ≤ (u e).2 ∧ (u e).2 ≤ 1) :
    markedOfferCost (repairEarlyOffers h u (realEarlyBuy K M D u)) = genuinePaidTotal K M D h u := by
  let F (e : CompleteEdge n) := if realEarlyBuy K M D u e = true then (u e).2 else 0
  have H (e) : (if (repairPaidOffer u (realEarlyBuy K M D u) e).offer.cheap = true then
      (repairPaidOffer u (realEarlyBuy K M D u) e).cost else 0) = F e := by
    simp [F,repairPaidOffer,completeEdgeOffer,boundedRepairWeight,min_eq_right (hw e).2,
      max_eq_right (hw e).1]
  unfold markedOfferCost repairEarlyOffers
  simp only [List.map_map,Function.comp_def,H]
  rw [nodup_list_sum_repair]
  · unfold genuinePaidTotal
    let L := (sortedOfferEdges u).filter (fun e => decide ((u e).1 ≤ h))
    have hL : L.toFinset = (Finset.univ : Finset (CompleteEdge n)).filter (fun e => (u e).1 ≤ h) := by
      ext e
      simp [L,mem_sortedOfferEdges]
    rw [hL,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    have he := ht e
    have hwe := hw e
    by_cases heh : (u e).1 ≤ h
    · simp only [heh,if_pos]
      unfold replayJump
      rw [if_pos ⟨he.1,heh⟩]
      unfold F realEarlyBuy genuinePaidScore classAcceptedWeight
      rw [actualVirtualReplay_causal K M D _ he.2,
        priorOffers_idempotent _ _ he.2]
      let B := actualVirtualReplay K M D (u e).1 u
      by_cases hb : B e.val.1 ≠ B e.val.2 <;>
        by_cases hpay : (u e).2 ≤ M/n ∧ D e ((u e).1, priorOffers (u e).1 u, B, (u e).2) = true <;>
        simp_all [B, hwe.1, and_assoc]
    · unfold replayJump
      simp [heh]
  · apply List.Nodup.filter
    apply (sortedOfferEdges_order u).imp
    intro a b hlt hab
    subst b
    exact (lt_irrefl _) hlt

#print axioms actualEarly_markedCost_eq
