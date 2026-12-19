import AABRepairActualChernoff
import AABRepairPlan

open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1700000
variable {n : ℕ}

def completeEdgeOffer (e : CompleteEdge n) (b : Bool) : Offer (Fin n) :=
  ⟨e.val.1,e.val.2,e.prop.ne,b⟩

def boundedRepairWeight (x : ℝ) : ℝ := max 0 (min 1 x)

def repairPaidOffer (u : OfferSample (CompleteEdge n)) (dec : CompleteEdge n → Bool) (e : CompleteEdge n) :
    PaidOffer (Fin n) := ⟨completeEdgeOffer e (dec e),boundedRepairWeight (u e).2⟩

def repairStageOffers (t s p : ℝ) (u : OfferSample (CompleteEdge n)) : List (PaidOffer (Fin n)) :=
  ((sortedOfferEdges u).filter fun e => decide (t < (u e).1 ∧ (u e).1 ≤ s)).map
    (repairPaidOffer u (fun e => decide (boundedRepairWeight (u e).2 ≤ p)))

def repairEndOffers (t : ℝ) (u : OfferSample (CompleteEdge n)) : List (PaidOffer (Fin n)) :=
  ((sortedOfferEdges u).filter fun e => decide (t < (u e).1)).map
    (repairPaidOffer u (fun _ => false))

def repairUnseenGraph (t : ℝ) (u : OfferSample (CompleteEdge n)) : SimpleGraph (Fin n) :=
  OfferGraph ((repairEndOffers t u).map PaidOffer.offer)

def repairStageTime (η : ℝ) (j : ℕ) : ℝ := 1-decayWidth η j

def calculatedRepairA (η q : ℝ) (base : SimpleGraph (Fin n)) (u : OfferSample (CompleteEdge n)) :
    ℕ → SimpleGraph (Fin n)
  | 0 => base
  | j+1 => runStage (repairUnseenGraph (repairStageTime η (j+1)) u)
      (calculatedRepairA η q base u j)
      ((repairStageOffers (repairStageTime η j) (repairStageTime η (j+1)) (stagePrice n η q j) u).map PaidOffer.offer)

theorem repairStageOffers_legal (t s p : ℝ) (u : OfferSample (CompleteEdge n)) :
    (∀ o ∈ repairStageOffers t s p u,o.cost ≤ 1) ∧
    (∀ o ∈ repairStageOffers t s p u,o.offer.cheap=true → o.cost ≤ p) := by
  constructor
  · intro o ho
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ho
    exact max_le (by norm_num) (min_le_left _ _)
  · intro o ho hc
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ho
    change decide (boundedRepairWeight (u e).2 ≤ p) = true at hc
    exact of_decide_eq_true hc

theorem repairEndOffers_legal (t : ℝ) (u : OfferSample (CompleteEdge n)) :
    (∀ o ∈ repairEndOffers t u,o.cost ≤ 1) ∧
    (∀ o ∈ repairEndOffers t u,o.offer.cheap=false) := by
  constructor
  · intro o ho
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ho
    exact max_le (by norm_num) (min_le_left _ _)
  · intro o ho
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ho
    rfl

theorem graph_membership_offers_from_edges {x y : Fin n} (l : List (CompleteEdge n))
    (u : OfferSample (CompleteEdge n)) (d : CompleteEdge n → Bool) :
    (OfferGraph ((l.map (repairPaidOffer u d)).map PaidOffer.offer)).Adj x y ↔
      ∃ e ∈ l,(singletonEdge e.val.1 e.val.2).Adj x y := by
  induction l with
  | nil => simp [OfferGraph]
  | cons e l ih =>
    simp only [List.map_cons,OfferGraph,sup_adj,ih,List.mem_cons]
    change ((∃ e' ∈ l,(singletonEdge e'.val.1 e'.val.2).Adj x y) ∨
      (singletonEdge e.val.1 e.val.2).Adj x y) ↔ _
    constructor
    · rintro (⟨e',h',he'⟩ | he)
      · exact ⟨e',Or.inr h',he'⟩
      · exact ⟨e,Or.inl rfl,he⟩
    · rintro ⟨e',he',hh⟩
      rcases he' with rfl | h'
      · exact Or.inr hh
      · exact Or.inl ⟨e',h',hh⟩

theorem repairUnseenGraph_decompose (t s p : ℝ) (hts : t ≤ s)
    (u : OfferSample (CompleteEdge n)) :
    repairUnseenGraph t u = repairUnseenGraph s u ⊔
      OfferGraph ((repairStageOffers t s p u).map PaidOffer.offer) := by
  apply SimpleGraph.ext
  funext x y
  apply propext
  unfold repairUnseenGraph repairStageOffers repairEndOffers
  simp only [sup_adj,graph_membership_offers_from_edges,List.mem_filter,mem_sortedOfferEdges,true_and,
    decide_eq_true_eq]
  constructor
  · rintro ⟨e,he,hxy⟩
    by_cases h : s < (u e).1
    · exact Or.inl ⟨e,h,hxy⟩
    · exact Or.inr ⟨e,⟨he,le_of_not_gt h⟩,hxy⟩
  · rintro (⟨e,he,hxy⟩ | ⟨e,he,hxy⟩)
    · exact ⟨e,hts.trans_lt he,hxy⟩
    · exact ⟨e,he.1,hxy⟩

#print axioms repairUnseenGraph_decompose

def canonicalCompleteEdge (x y : Fin n) (hne : x ≠ y) : CompleteEdge n :=
  if h : x < y then ⟨(x,y),h⟩ else ⟨(y,x),lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩

theorem singletonEdge_canonical_adj (x y : Fin n) (hne : x ≠ y) :
    (singletonEdge (canonicalCompleteEdge x y hne).val.1 (canonicalCompleteEdge x y hne).val.2).Adj x y := by
  by_cases h : x < y
  · simp [canonicalCompleteEdge,h,singletonEdge,fromEdgeSet_adj,hne]
  · simp [canonicalCompleteEdge,h,singletonEdge,fromEdgeSet_adj,hne,Sym2.eq_iff]

theorem singletonEdge_canonical_unique (x y : Fin n) (hne : x ≠ y) (e : CompleteEdge n)
    (he : (singletonEdge e.val.1 e.val.2).Adj x y) :
    e = canonicalCompleteEdge x y hne := by
  rcases singletonEdge_adj he with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · have hh : x < y := by rw [hx,hy]; exact e.prop
    apply Subtype.ext
    simpa [canonicalCompleteEdge,hh] using (Prod.ext hx.symm hy.symm : e.val=(x,y))
  · have hh : y < x := by rw [hx,hy]; exact e.prop
    apply Subtype.ext
    simpa [canonicalCompleteEdge,not_lt_of_ge hh.le] using (Prod.ext hy.symm hx.symm : e.val=(y,x))

theorem repairUnseenGraph_edges (t : ℝ) (u : OfferSample (CompleteEdge n)) (x y : Fin n) (hne : x ≠ y) :
    (repairUnseenGraph t u).Adj x y ↔ t < (u (canonicalCompleteEdge x y hne)).1 := by
  unfold repairUnseenGraph repairEndOffers
  simp only [graph_membership_offers_from_edges,List.mem_filter,mem_sortedOfferEdges,true_and,decide_eq_true_eq]
  constructor
  · rintro ⟨e,he,hxy⟩
    rwa [singletonEdge_canonical_unique x y hne e hxy] at he
  · intro h
    exact ⟨_,h,singletonEdge_canonical_adj x y hne⟩

theorem repairUnseenGraph_actual_cut_card (t : ℝ) (u : OfferSample (CompleteEdge n))
    (S : Finset (Fin n)) : ((cutFor (repairUnseenGraph t u) S).card:ℝ) =
      unseenCount t (cutEdges S Sᶜ) u := by
  classical
  let G := repairUnseenGraph t u
  let C := (cutEdges S Sᶜ).filter (fun e => t < (u e).1)
  have hdis : Disjoint S Sᶜ := disjoint_compl_right
  let equiv := cutEdgeEquiv (U:=S) (V:=Sᶜ) hdis
  have heq (p : S × (Sᶜ : Finset (Fin n))) :
      G.Adj p.1.val p.2.val ↔ t < (u (equiv p).val).1 := by
    have hne : p.1.val ≠ p.2.val := fun h =>
      (Finset.disjoint_left.mp hdis) p.1.prop (h ▸ p.2.prop)
    have h := repairUnseenGraph_edges t u p.1.val p.2.val hne
    have he : (equiv p).val = canonicalCompleteEdge p.1.val p.2.val hne := by
      change (orderedCutEdge hdis p).val = _
      by_cases h : p.1.val < p.2.val <;> simp [orderedCutEdge,canonicalCompleteEdge,h]
    rwa [he]
  let e₁ : (cutFor G S) ≃ {p : S × (Sᶜ : Finset (Fin n)) // G.Adj p.1.val p.2.val} :=
    { toFun := fun p =>
        let h := Finset.mem_filter.mp p.prop
        let hp := Finset.mem_product.mp h.1
        ⟨(⟨p.val.1,hp.1⟩,⟨p.val.2,hp.2⟩),h.2⟩
      invFun := fun p => ⟨(p.val.1.val,p.val.2.val),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨p.val.1.prop,p.val.2.prop⟩,p.prop⟩⟩
      left_inv := fun p => Subtype.ext rfl
      right_inv := fun p => Subtype.ext rfl }
  let e₂ := equiv.subtypeEquiv (p := fun p => G.Adj p.1.val p.2.val) (q := fun e => t < (u e.val).1) heq
  let e₃ : {e : cutEdges S Sᶜ // t < (u e.val).1} ≃ C :=
    { toFun := fun e => ⟨e.val.val,Finset.mem_filter.mpr ⟨e.val.prop,e.prop⟩⟩
      invFun := fun e => ⟨⟨e.val,(Finset.mem_filter.mp e.prop).1⟩,(Finset.mem_filter.mp e.prop).2⟩
      left_inv := fun e => Subtype.ext rfl
      right_inv := fun e => Subtype.ext rfl }
  have hcard := Fintype.card_congr (e₁.trans (e₂.trans e₃))
  simp only [Fintype.card_coe] at hcard
  change ((cutFor G S).card:ℝ) = _
  rw [hcard]
  unfold C unseenCount unseenIndicator
  rw [← Finset.sum_filter]
  simp

theorem repairUnseenGraph_markChernoff {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (S : Finset (Fin n)) :
    (genuineMarkedArrival (CompleteEdge n)).real {u |
      ((cutFor (repairUnseenGraph t u) S).card:ℝ) < (1-t)*S.card*(n-S.card:ℕ)/2} ≤
      Real.exp (-(1-t)*S.card*(n-S.card:ℕ)/8) := by
  have hcard : (cutEdges S Sᶜ).card = S.card*(n-S.card) := by
    rw [cutEdges_cross_card disjoint_compl_right,Finset.card_compl,Fintype.card_fin]
  have H := actual_unseen_count_multiplicative_lower_tail t ht0 ht1 (cutEdges S Sᶜ)
  simp_rw [repairUnseenGraph_actual_cut_card]
  simpa only [hcard,Nat.cast_mul,mul_assoc] using H

#print axioms repairUnseenGraph_markChernoff
