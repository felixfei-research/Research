import AABRankDecision
open MeasureTheory ProbabilityTheory Set Function Finset Filter OnlineTreeControl SimpleGraph
open scoped ENNReal BigOperators
noncomputable section
namespace AABRank
open Classical AABFluid
variable {n : ℕ}
abbrev Nedge (n : ℕ) := Fintype.card (CompleteEdge n)

def reClock {k : ℕ} (z : Encoded k) (s : Times k) : Encoded k := ((z.1.1,s),z.2)

theorem reClock_order (z : Encoded (Nedge n)) (s : Times (Nedge n))
    (hs : StrictMono z.1.2) (hs' : StrictMono s) :
    sortedOfferEdges (decode (CompleteEdge n) (reClock z s)) =
      sortedOfferEdges (decode (CompleteEdge n) z) := by
  unfold sortedOfferEdges
  rw [decode_permutation _ _ hs', decode_permutation _ _ hs]
  rfl

theorem reClock_lt (z : Encoded (Nedge n)) (s : Times (Nedge n))
    (hs : StrictMono z.1.2) (hs' : StrictMono s) (e f : CompleteEdge n) :
    (decode (CompleteEdge n) (reClock z s) f).1 < (decode _ (reClock z s) e).1 ↔
      (decode (CompleteEdge n) z f).1 < (decode _ z e).1 :=
  hs'.lt_iff_lt.trans hs.lt_iff_lt.symm

theorem replay_reClock_agrees (z : Encoded (Nedge n)) (s : Times (Nedge n))
    (hs : StrictMono z.1.2) (hs' : StrictMono s)
    (D D' : Decision n)
    (hD : ∀ e b, D' e ((decode _ (reClock z s) e).1,
       priorOffers (decode _ (reClock z s) e).1 (decode _ (reClock z s)),b,(decode _ (reClock z s) e).2) =
      D e ((decode _ z e).1,priorOffers (decode _ z e).1 (decode _ z),b,(decode _ z e).2)) :
    (∀ e, actualVirtualReplay n n D' (decode _ (reClock z s) e).1 (decode _ (reClock z s)) =
          actualVirtualReplay n n D (decode _ z e).1 (decode _ z)) ∧
    shadowPurchasedList D' (decode _ (reClock z s)) = shadowPurchasedList D (decode _ z) ∧
    shadowTotal D' (decode _ (reClock z s)) = shadowTotal D (decode _ z) := by
  let u : OfferSample (CompleteEdge n) := decode _ z
  let u' : OfferSample (CompleteEdge n) := decode _ (reClock z s)
  have hOrd := reClock_order z s hs hs'
  have hStep (edge e : CompleteEdge n) (b : VirtualPartition n) :
      virtualOfferStep n n D' (u' e).1 u' b edge = virtualOfferStep n n D (u e).1 u b edge := by
    unfold virtualOfferStep
    have hh : (u' edge).1 < (u' e).1 ↔ (u edge).1 < (u e).1 := reClock_lt z s hs hs' e edge
    have hd := hD edge b
    change D' edge ((u' edge).1,priorOffers (u' edge).1 u',b,(u' edge).2) =
      D edge ((u edge).1,priorOffers (u edge).1 u,b,(u edge).2) at hd
    have hw : (u' edge).2 = (u edge).2 := rfl
    rw [hw] at hd
    simp only [hh,hw,hd]
  have hr (e : CompleteEdge n) : actualVirtualReplay n n D' (u' e).1 u' =
      actualVirtualReplay n n D (u e).1 u := by
    unfold actualVirtualReplay fixedVirtualReplay
    rw [hOrd]
    have hh : virtualOfferStep n n D' (u' e).1 u' = virtualOfferStep n n D (u e).1 u :=
      funext fun b => funext fun edge => hStep edge e b
    exact congrArg (fun f => (sortedOfferEdges u).foldl f (initialPartition n)) hh
  have hb (e : CompleteEdge n) : shadowBought D' u' e ↔ shadowBought D u e := by
    unfold shadowBought
    dsimp only
    rw [hr e, hD]
    rfl
  refine ⟨hr, ?_, ?_⟩
  · unfold shadowPurchasedList
    rw [hOrd]
    apply List.filter_congr
    intro e _
    change decide (shadowBought D' u' e) = decide (shadowBought D u e)
    simp only [hb]
  · unfold shadowTotal
    apply Finset.sum_congr rfl
    intro e _
    unfold shadowPaidAmount
    rw [hb]
    rfl

theorem rank_schedule_invariance (z : Encoded (Nedge n)) (s : Times (Nedge n))
    (hs : StrictMono z.1.2) (hs' : StrictMono s)
    (ht : ∀ i, z.1.2 i ≤ 1) (ht' : ∀ i, s i ≤ 1) (R : RankDecision n) :
    shadowPurchasedList (rawFromRank R) (decode _ (reClock z s)) =
      shadowPurchasedList (rawFromRank R) (decode _ z) ∧
    shadowTotal (rawFromRank R) (decode _ (reClock z s)) =
      shadowTotal (rawFromRank R) (decode _ z) := by
  refine (replay_reClock_agrees z s hs hs' _ _ (fun e b => ?_)).2
  rw [rawFromRank_on_decoded R (reClock z s) hs' e b (ht' _),
    rawFromRank_on_decoded R z hs e b (ht _)]
  rfl

theorem frozen_schedule_invariance (z : Encoded (Nedge n)) (s : Times (Nedge n))
    (hs : StrictMono z.1.2) (hs' : StrictMono s)
    (ht' : ∀ i, s i ≤ 1) (D : Decision n) :
    shadowPurchasedList (rawFromRank (freezeSchedule D z.1.2)) (decode _ (reClock z s)) =
      shadowPurchasedList D (decode _ z) ∧
    shadowTotal (rawFromRank (freezeSchedule D z.1.2)) (decode _ (reClock z s)) =
      shadowTotal D (decode _ z) := by
  refine (replay_reClock_agrees z s hs hs' _ _ (fun e b => ?_)).2
  rw [rawFromRank_on_decoded (freezeSchedule D z.1.2) (reClock z s) hs' e b (ht' _)]
  exact freezeSchedule_on_decoded D z hs e b
#print axioms rank_schedule_invariance
#print axioms frozen_schedule_invariance
end AABRank
