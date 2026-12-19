import AABRepairDecisionTape
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
set_option maxHeartbeats 1000000

def safeguardBeforeGraph (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n)
    (e : CompleteEdge n) (u : RepairTape n) : SimpleGraph (Fin n) :=
  runStage (repairUnseenGraph (u e).1 u ⊔ singletonEdge e.val.1 e.val.2) ⊥
    ((wholeRepairBefore η q J K M D (u e).1 u).map PaidOffer.offer)

def safeguardBuy (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n) (e : CompleteEdge n)
    (u : RepairTape n) : Bool :=
  let A := safeguardBeforeGraph η q J K M D e u
  decide (¬A.Reachable e.val.1 e.val.2 ∧
    (wholeRepairFlag η q J K M D u e = true ∨ ¬(A ⊔ repairUnseenGraph (u e).1 u).Connected))

def actualSafeguardDecision (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n) : Decision n :=
  fun e z => safeguardBuy η q J K M D e (restoreCurrentOffer e z.1 z.2.2.2 z.2.1)

theorem safeguardBuy_causal (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n)
    (e : CompleteEdge n) (u : RepairTape n) (ha : (u e).1 ≤ 1) :
    safeguardBuy η q J K M D e (currentOffers (u e).1 u) =
      safeguardBuy η q J K M D e u := by
  have he : currentOffers (u e).1 u e = u e := by simp [currentOffers]
  have hU := repairUnseenGraph_current u (s:=(u e).1) (t:=(u e).1) le_rfl ha
  have hB := wholeRepairBefore_current η q J K M D u ha
  unfold safeguardBuy safeguardBeforeGraph
  simp only [he,hU,hB,wholeRepairFlag_causal η q J K M D u e ha le_rfl]

theorem actualSafeguardDecision_matches (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n)
    (e : CompleteEdge n) (u : RepairTape n) (b : VirtualPartition n)
    (hd : Function.Injective (fun i => (u i).1)) (ha : (u e).1 ≤ 1) :
    actualSafeguardDecision η q J K M D e ((u e).1,priorOffers (u e).1 u,b,(u e).2) =
      safeguardBuy η q J K M D e u := by
  unfold actualSafeguardDecision
  rw [restoreCurrentOffer_actual u e hd,safeguardBuy_causal η q J K M D e u ha]

theorem sortedPost_is_future (u : RepairTape n) (e : CompleteEdge n) (pre post : List (CompleteEdge n))
    (hT : sortedOfferEdges u = pre ++ e::post)
    (hD : Function.Injective (fun i => (u i).1)) :
    (sortedOfferEdges u).filter (fun i => decide ((u e).1 < (u i).1)) = post := by
  have hs := sortedOfferEdges_strict_time u hD
  rw [hT] at hs ⊢
  have hpre (i) (hi : i∈pre) : ¬(u e).1 < (u i).1 :=
    not_lt_of_gt ((List.pairwise_append.mp hs).2.2 i hi e (List.mem_cons_self ..))
  have hp (i) (hi : i∈post) : (u e).1 < (u i).1 :=
    (List.pairwise_cons.mp (List.pairwise_append.mp hs).2.1).1 i hi
  rw [List.filter_append,List.filter_eq_nil_iff.mpr (fun i hi => by simp [hpre i hi]),List.filter_cons,
    List.filter_eq_self.mpr (fun i hi => by simp [hp i hi])]
  simp

theorem safeguard_actual_pre_post (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n)
    (e : CompleteEdge n) (u : RepairTape n) (pre post : List (CompleteEdge n))
    (hT : sortedOfferEdges u = pre ++ e::post)
    (hD : Function.Injective (fun i => (u i).1)) :
    let p := repairPaidOffer u (wholeRepairFlag η q J K M D u)
    let P := (pre.map p).map PaidOffer.offer
    let Q := (post.map p).map PaidOffer.offer
    safeguardBeforeGraph η q J K M D e u = runStage (OfferGraph ((p e).offer :: Q)) ⊥ P ∧
    repairUnseenGraph (u e).1 u = OfferGraph Q := by
  dsimp only
  have hpre : prefixOfferEdges u (u e).1 = pre := by
    unfold prefixOfferEdges
    rw [hT]
    exact prefixAt_split _ _ _ _ (hT ▸ sortedOfferEdges_strict_time u hD)
  have hpost := sortedPost_is_future u e pre post hT hD
  have hG : repairUnseenGraph (u e).1 u =
      OfferGraph ((post.map (repairPaidOffer u (wholeRepairFlag η q J K M D u))).map PaidOffer.offer) := by
    apply SimpleGraph.ext
    funext x y
    apply propext
    unfold repairUnseenGraph repairEndOffers
    rw [hpost,graph_membership_offers_from_edges,graph_membership_offers_from_edges]
  refine ⟨?_,hG⟩
  unfold safeguardBeforeGraph wholeRepairBefore
  rw [hpre,hG]
  rfl

#print axioms actualSafeguardDecision_matches
#print axioms safeguard_actual_pre_post
