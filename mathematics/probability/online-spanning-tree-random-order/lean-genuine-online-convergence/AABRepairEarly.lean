import AABRepairFrozenMarks
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}

def repairEarlyOffers (h : ℝ) (u : OfferSample (CompleteEdge n)) (buy : CompleteEdge n → Bool) :
    List (PaidOffer (Fin n)) :=
  ((sortedOfferEdges u).filter fun e => decide ((u e).1 ≤ h)).map (repairPaidOffer u buy)

def actualEarlyProtectedGraph (h : ℝ) (u : OfferSample (CompleteEdge n))
    (buy : CompleteEdge n → Bool) : SimpleGraph (Fin n) :=
  runStage (repairUnseenGraph h u) ⊥ ((repairEarlyOffers h u buy).map PaidOffer.offer)

theorem repairEarly_and_unseen_eq_top (h : ℝ) (u : OfferSample (CompleteEdge n))
    (buy : CompleteEdge n → Bool) :
    repairUnseenGraph h u ⊔ OfferGraph ((repairEarlyOffers h u buy).map PaidOffer.offer) = ⊤ := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  simp only [sup_adj,top_adj]
  constructor
  · rintro (ha|ha) <;> exact SimpleGraph.ne_of_adj _ ha
  · intro hne
    let e := canonicalCompleteEdge x y hne
    by_cases H : h < (u e).1
    · exact Or.inl ((repairUnseenGraph_edges h u _ _ hne).2 H)
    · right
      unfold repairEarlyOffers
      apply (graph_membership_offers_from_edges _ _ _).2
      exact ⟨e, by simp [mem_sortedOfferEdges,le_of_not_gt H], singletonEdge_canonical_adj x y hne⟩

theorem actualEarlyProtectedGraph_with_unseen_connected [Nonempty (Fin n)]
    (h : ℝ) (u : OfferSample (CompleteEdge n)) (buy : CompleteEdge n → Bool) :
    (actualEarlyProtectedGraph h u buy ⊔ repairUnseenGraph h u).Connected := by
  unfold actualEarlyProtectedGraph
  apply stage_protected
  rw [bot_sup_eq,repairEarly_and_unseen_eq_top]
  exact SimpleGraph.connected_top

#print axioms actualEarlyProtectedGraph_with_unseen_connected

theorem repairUnseenGraph_current (u : OfferSample (CompleteEdge n)) {s t : ℝ}
    (hst : s ≤ t) (ht : t ≤ 1) :
    repairUnseenGraph s (currentOffers t u) = repairUnseenGraph s u := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  by_cases hn : x ≠ y
  · rw [repairUnseenGraph_edges _ _ _ _ hn, repairUnseenGraph_edges _ _ _ _ hn]
    let e := canonicalCompleteEdge x y hn
    change s < (currentOffers t u e).1 ↔ s < (u e).1
    by_cases h : (u e).1 ≤ t
    · simp [currentOffers,h]
    · simp [currentOffers,h,show s < 2 by linarith, hst.trans_lt (lt_of_not_ge h)]
  · have hz : x = y := not_ne_iff.mp hn
    subst y
    simp

def inclusiveEdgePrefix {E : Type*} [Fintype E] (a : ℝ) (u : OfferSample E) : List E :=
  (sortedOfferEdges u).filter (fun e => decide ((u e).1 ≤ a))

theorem inclusiveEdgePrefix_current {E : Type*} [Fintype E] (u : OfferSample E) {a t : ℝ}
    (hat : a ≤ t) (ht : t ≤ 1) :
    inclusiveEdgePrefix a (currentOffers t u) = inclusiveEdgePrefix a u := by
  have H (e : E) : ((currentOffers t u) e).1 ≤ a ↔ (u e).1 ≤ a := by
    by_cases h : (u e).1 ≤ t
    · simp [currentOffers,h]
    · have h1 : ¬(u e).1 ≤ a := fun hh => h (hh.trans hat)
      have h2 : ¬(2:ℝ) ≤ a := by linarith
      simp [currentOffers,h,h1,h2]
  have hm (e : E) : e ∈ inclusiveEdgePrefix a (currentOffers t u) ↔ e ∈ inclusiveEdgePrefix a u := by
    simp [inclusiveEdgePrefix,List.mem_filter,mem_sortedOfferEdges,H]
  have ho' (v : OfferSample E) : (inclusiveEdgePrefix a v).Pairwise (sortedKeyOrder v) :=
    (sortedOfferEdges_order v).filter _
  have ho : (inclusiveEdgePrefix a (currentOffers t u)).Pairwise (sortedKeyOrder u) := by
    refine (ho' _).imp_of_mem ?_
    intro x y hx hy hxy
    have ex : (u x).1 ≤ t := (of_decide_eq_true (List.mem_filter.mp ((hm x).mp hx)).2).trans hat
    have ey : (u y).1 ≤ t := (of_decide_eq_true (List.mem_filter.mp ((hm y).mp hy)).2).trans hat
    simpa [sortedKeyOrder,offerClockKeys,currentOffers,ex,ey] using hxy
  have hn (l : List E) (hl : l.Pairwise (sortedKeyOrder u)) : l.Nodup := by
    apply hl.imp
    intro x y h he
    subst y
    exact (lt_irrefl _) h
  exact List.Perm.eq_of_sorted (by intro i j _ _ hi hj; exact False.elim (lt_asymm hi hj))
    ho (ho' _) ((List.perm_ext_iff_of_nodup (hn _ ho) (hn _ (ho' _))).mpr hm)

#print axioms repairUnseenGraph_current
#print axioms inclusiveEdgePrefix_current

def markedOfferCost {V : Type*} (l : List (PaidOffer V)) : ℝ :=
  (l.map (fun o => if o.offer.cheap = true then o.cost else 0)).sum

theorem stageSpend_le_markedOfferCost {V : Type*} [Finite V] (Later A : SimpleGraph V)
    (l : List (PaidOffer V)) (hL : Later.Connected)
    (hn : ∀ o ∈ l, 0 ≤ o.cost) :
    stageSpend Later A l ≤ markedOfferCost l := by
  classical
  induction l generalizing A with
  | nil => simp [stageSpend,markedOfferCost]
  | cons o l ih =>
    let U := Later ⊔ OfferGraph (l.map PaidOffer.offer)
    let B := step A U o.offer
    have hconn : (A ⊔ U).Connected := hL.mono (le_sup_left.trans le_sup_right)
    have hr := ih B (fun e he => hn e (List.mem_cons_of_mem _ he))
    change (if ¬A.Reachable o.offer.x o.offer.y ∧
      (o.offer.cheap = true ∨ ¬(A⊔U).Connected) then o.cost else 0) +
      stageSpend Later B l ≤ (if o.offer.cheap = true then o.cost else 0) + markedOfferCost l
    apply add_le_add _ hr
    by_cases hc : o.offer.cheap = true
    · by_cases hh : A.Reachable o.offer.x o.offer.y
      · simp [hh,hc,hn o (List.mem_cons_self)]
      · simp [hh,hc]
    · simp [hc,hconn]

theorem actualEarly_repair_cost_pathwise (h : ℝ) (u : OfferSample (CompleteEdge n))
    (buy : CompleteEdge n → Bool) :
    stageSpend (repairUnseenGraph h u) ⊥ (repairEarlyOffers h u buy) ≤
    markedOfferCost (repairEarlyOffers h u buy) +
      (if (repairUnseenGraph h u).Connected then 0 else (n:ℝ)) := by
  classical
  let U := repairUnseenGraph h u
  let L := repairEarlyOffers h u buy
  have hn (o) (ho : o ∈ L) : 0 ≤ o.cost := by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ho
    exact le_max_left _ _
  by_cases hh : U.Connected
  · simp only [show (repairUnseenGraph h u).Connected from hh, if_pos, add_zero]
    exact stageSpend_le_markedOfferCost U ⊥ L hh hn
  · simp only [show ¬(repairUnseenGraph h u).Connected from hh,if_false]
    have h1 (o) (ho : o ∈ L) : o.cost ≤ 1 := by
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp ho
      exact max_le zero_le_one (min_le_left _ _)
    have H := stage_cost_by_component_drop U ⊥ L 1 zero_le_one
      (fun o ho => Or.inl (h1 o ho))
    have hcard : components (⊥ : SimpleGraph (Fin n)) ≤ n := by
      have K := Nat.card_le_card_of_surjective
        ((⊥ : SimpleGraph (Fin n)).connectedComponentMk) Quot.mk_surjective
      simpa [components] using K
    have hcomp : (components (⊥ : SimpleGraph (Fin n)) : ℝ) ≤ n := by exact_mod_cast hcard
    have hr : 0 ≤ (components (runStage U ⊥ (L.map PaidOffer.offer)) : ℝ) := Nat.cast_nonneg _
    have hm : 0 ≤ markedOfferCost L := by
      unfold markedOfferCost
      apply List.sum_nonneg
      intro r hr
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
      split
      · exact hn e he
      · exact le_rfl
    simp only [one_mul] at H
    change stageSpend U ⊥ L ≤ markedOfferCost L + _
    linarith

#print axioms actualEarly_repair_cost_pathwise
