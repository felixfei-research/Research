import AABRepairDecisionMembership
import AABRepairEarlyPaid
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
set_option maxHeartbeats 1400000

theorem safeguardSpend_chronological_equals_shadow (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n)
    (u : RepairTape n) (hn : 0 < n)
    (ht : ∀ e, (u e).1 ≤ 1) (hw : ∀ e, 0 ≤ (u e).2 ∧ (u e).2 ≤ 1)
    (hd : Function.Injective (fun i => (u i).1)) :
    stageSpend ⊥ ⊥ (wholeChronologicalOffers η q J K M D u) =
      shadowTotal (actualSafeguardDecision η q J K M D) u := by
  let T := sortedOfferEdges u
  let D' := actualSafeguardDecision η q J K M D
  let buy (e : CompleteEdge n) := safeguardBuy η q J K M D e u
  let L (e : CompleteEdge n) := repairPaidOffer u (wholeRepairFlag η q J K M D u) e
  let o (e : CompleteEdge n) := (L e).offer
  let G (p r : List (CompleteEdge n)) := runStage (OfferGraph (r.map o)) ⊥ (p.map o)
  obtain ⟨hb,_⟩ := exactSafeguard_fullReplay η q J K M D u hn ht (fun e => (hw e).2) hd
  have hgStep (p r : List (CompleteEdge n)) (e : CompleteEdge n) :
      G (p++[e]) r = step (G p (e::r)) (OfferGraph (r.map o)) (o e) := by
    unfold G
    simp only [List.map_append,List.map_cons,List.map_nil]
    rw [repairRunStage_append,runStage]
    simp [OfferGraph,runStage]
  have hlocal (p r : List (CompleteEdge n)) (e : CompleteEdge n) (htp : T = p++e::r) :
      buy e = decide (¬(G p (e::r)).Reachable e.val.1 e.val.2 ∧
        ((o e).cheap = true ∨ ¬(G p (e::r) ⊔ OfferGraph (r.map o)).Connected)) := by
    obtain ⟨hpre,hpost⟩ := safeguard_actual_pre_post η q J K M D e u p r htp hd
    unfold buy safeguardBuy
    rw [hpre,hpost]
    simp [G,o,L,repairPaidOffer,completeEdgeOffer,List.map_map,Function.comp_def]
  have hfold (r p : List (CompleteEdge n)) (hp : T = p++r) :
      stageSpend ⊥ (G p r) (r.map L) = (r.map (shadowPaidAmount D' u)).sum := by
    induction r generalizing p with
    | nil => rfl
    | cons e r ih =>
      have h := ih (p++[e]) (by simpa [List.append_assoc] using hp)
      rw [hgStep] at h
      have he : (L e).cost = (u e).2 := by
        simp [L,repairPaidOffer,boundedRepairWeight,(hw e).1,(hw e).2,
          min_eq_right (hw e).2,max_eq_right (hw e).1]
      have hsum : ((e::r).map (shadowPaidAmount D' u)).sum =
          (if buy e = true then (u e).2 else 0) + (r.map (shadowPaidAmount D' u)).sum := by
        simp only [List.map_cons,List.sum_cons]
        congr 1
        unfold shadowPaidAmount
        rw [hb e]
        by_cases H : buy e = true
        · have Hx27 : safeguardBuy η q J K M D e u = true := H
          simp [H,Hx27]
        · have Hx27 : ¬safeguardBuy η q J K M D e u = true := H
          simp [H,Hx27]
      rw [hsum,List.map_cons,stageSpend,bot_sup_eq]
      have hor : (r.map L).map PaidOffer.offer = r.map o := by simp [o,List.map_map,Function.comp_def]
      rw [hor,h,he]
      have hlocal' := hlocal p r e hp
      change buy e = decide (¬(G p (e::r)).Reachable (o e).x (o e).y ∧
        ((o e).cheap = true ∨ ¬(G p (e::r) ⊔ OfferGraph (r.map o)).Connected)) at hlocal'
      rw [hlocal']
      by_cases H : ¬(G p (e::r)).Reachable (o e).x (o e).y ∧
        ((o e).cheap = true ∨ ¬(G p (e::r) ⊔ OfferGraph (r.map o)).Connected) <;> simp [H,o]
  have H := hfold T [] (by simp)
  change stageSpend ⊥ (G [] T) (T.map L) = shadowTotal D' u
  rw [H,nodup_list_sum_repair T (sortedOfferEdges_nodup_actual u)]
  have hT : T.toFinset = Finset.univ := by ext e; simp [T,mem_sortedOfferEdges]
  rw [hT]
  rfl

#print axioms safeguardSpend_chronological_equals_shadow
