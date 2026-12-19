import AABRepairDecisionMeas
import AABActualShadowExpectation
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
set_option maxHeartbeats 1500000
local instance : MeasurableSpace (Option (Fin n)) := ⊤

theorem poolPhysical_full (b : VirtualPartition n) : poolPhysical n b = b := by
  funext x
  have h : (blockMembers b (b x)).card ≤ n := by simpa using Finset.card_le_univ (blockMembers b (b x))
  simp only [poolPhysical,not_lt_of_ge h,if_false]

theorem virtualMerge_full_raw (b : VirtualPartition n) (hb : rawPhysical b) (e : CompleteEdge n) :
    virtualMerge b n (b e.val.1) (b e.val.2) = edgeAddRaw b e := by
  simpa only [poolPhysical_full] using (poolPhysical_step_comm b hb n e.val.1 e.val.2).symm

theorem exactSafeguard_fullReplay (η q : ℝ) (J K : ℕ) (M : ℝ) (D : Decision n)
    (u : RepairTape n) (hn : 0 < n)
    (ht : ∀ e, (u e).1 ≤ 1) (hw : ∀ e, (u e).2 ≤ 1)
    (hd : Function.Injective (fun i => (u i).1)) :
    let D' := actualSafeguardDecision η q J K M D
    let buy := fun e => safeguardBuy η q J K M D e u
    (∀ e, shadowBought D' u e ↔ buy e = true) ∧
    selectedGraph n (shadowPurchasedList D' u) =
      runStage ⊥ ⊥ ((wholeChronologicalOffers η q J K M D u).map PaidOffer.offer) := by
  let T := sortedOfferEdges u
  let D' := actualSafeguardDecision η q J K M D
  let buy (e : CompleteEdge n) := safeguardBuy η q J K M D e u
  let o (e : CompleteEdge n) := completeEdgeOffer e (wholeRepairFlag η q J K M D u e)
  let b (p : List (CompleteEdge n)) :=
    p.foldl (virtualAdvance n n D' u) (initialPartition n)
  let G (p r : List (CompleteEdge n)) := runStage (OfferGraph (r.map o)) ⊥ (p.map o)
  let S (p : List (CompleteEdge n)) := p.filter buy
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hone : (n:ℝ)/(n:ℝ) = 1 := div_self hn'
  have hpre (p r : List (CompleteEdge n)) (e : CompleteEdge n) (htp : T = p++e::r) :
      actualVirtualReplay n n D' (u e).1 u = b p := by
    have hp : prefixOfferEdges u (u e).1 = p := by
      unfold prefixOfferEdges
      change T.filter _ = p
      rw [htp]
      exact prefixAt_split _ p r e (htp ▸ sortedOfferEdges_strict_time u hd)
    rw [actualVirtualReplay_prefix_advances,hp]
  have hlocal (p r : List (CompleteEdge n)) (e : CompleteEdge n) (htp : T = p++e::r) :
      buy e = decide (¬(G p (e::r)).Reachable e.val.1 e.val.2 ∧
        ((o e).cheap = true ∨ ¬(G p (e::r) ⊔ OfferGraph (r.map o)).Connected)) := by
    obtain ⟨hpre,hpost⟩ := safeguard_actual_pre_post η q J K M D e u p r htp hd
    unfold buy safeguardBuy
    change safeguardBeforeGraph η q J K M D e u = _ at hpre
    rw [hpre,hpost]
    simp [G,o,repairPaidOffer,completeEdgeOffer,List.map_map,Function.comp_def]
  have hgStep (p r : List (CompleteEdge n)) (e : CompleteEdge n) :
      G (p++[e]) r = step (G p (e::r)) (OfferGraph (r.map o)) (o e) := by
    unfold G
    simp only [List.map_append,List.map_cons,List.map_nil]
    rw [repairRunStage_append,runStage]
    simp [OfferGraph,runStage]
  have hloop (r p : List (CompleteEdge n)) (hp : T = p++r)
      (hb : b p = rawFromEdges n (S p)) (hg : G p r = selectedGraph n (S p)) :
      (∀ e∈r, shadowBought D' u e ↔ buy e = true) ∧
      selectedGraph n (S T) = G T [] := by
    induction r generalizing p with
    | nil =>
      simp only [List.append_nil] at hp
      rw [hp]
      exact ⟨by simp,hg.symm⟩
    | cons e r ih =>
      have hB : b (p++[e]) = if buy e then edgeAddRaw (b p) e else b p := by
        unfold b
        rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
        change virtualAdvance n n D' u (b p) e = _
        conv_lhs => unfold virtualAdvance virtualAccept
        have hm : D' e ((u e).1, priorOffers (u e).1 u, b p, (u e).2) = buy e :=
          actualSafeguardDecision_matches η q J K M D e u _ hd (ht e)
        have hwe : (u e).2 ≤ (n:ℝ)/n := hone.symm ▸ hw e
        rw [hm]
        by_cases he : buy e = true
        · rw [if_pos ⟨hwe,he⟩,if_pos he]
          exact virtualMerge_full_raw _ (hb.symm ▸ rawFromEdges_raw _ _) _
        · rw [if_neg (fun hf => he hf.2),if_neg he]
      have hBuy : shadowBought D' u e ↔ buy e = true := by
        change ((u e).2 ≤ (n:ℝ)/n ∧
          D' e ((u e).1,priorOffers (u e).1 u,actualVirtualReplay n n D' (u e).1 u,(u e).2) = true ∧
          actualVirtualReplay n n D' (u e).1 u e.val.1 ≠ actualVirtualReplay n n D' (u e).1 u e.val.2) ↔ _
        rw [hpre p r e hp,hone]
        have hm : D' e ((u e).1, priorOffers (u e).1 u,b p,(u e).2) = buy e :=
          actualSafeguardDecision_matches η q J K M D e u _ hd (ht e)
        rw [hm]
        constructor
        · exact fun h => h.2.1
        · intro he
          refine ⟨hw e,he,?_⟩
          have hl := (selectedGraph_exactLabels n (S p)) e.val.1 e.val.2
          rw [← hb,← hg] at hl
          have hs : ¬(G p (e::r)).Reachable e.val.1 e.val.2 :=
            (of_decide_eq_true ((hlocal p r e hp).symm.trans he)).1
          exact fun hh => hs (hl.mp hh)
      have hg' : G (p++[e]) r = selectedGraph n (S (p++[e])) := by
        rw [hgStep]
        unfold S
        rw [List.filter_append]
        by_cases he : buy e = true
        · have hl := of_decide_eq_true ((hlocal p r e hp).symm.trans he)
          have ht' : ¬(G p (e::r)).Reachable (o e).x (o e).y ∧
            ((o e).cheap = true ∨ ¬(G p (e::r) ⊔ OfferGraph (r.map o)).Connected) := hl
          rw [step,if_pos ht']
          simp [List.filter_cons,he,selectedGraph,List.foldl_append,o,Offer.graph,completeEdgeOffer,hg,S]
        · have hl := fun h => he ((hlocal p r e hp).trans (decide_eq_true h))
          have ht' : ¬(¬(G p (e::r)).Reachable (o e).x (o e).y ∧
            ((o e).cheap = true ∨ ¬(G p (e::r) ⊔ OfferGraph (r.map o)).Connected)) := hl
          rw [step,if_neg ht']
          simpa [List.filter_cons,he,S] using hg
      have hb' : b (p++[e]) = rawFromEdges n (S (p++[e])) := by
        rw [hB,hb]
        unfold S
        rw [List.filter_append]
        by_cases he : buy e = true <;> simp [List.filter_cons,he,rawFromEdges,List.foldl_append]
      obtain ⟨hh,hg''⟩ := ih (p++[e]) (by simpa [List.append_assoc] using hp) hb' hg'
      refine ⟨?_,hg''⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hBuy
      · exact hh i hi
  obtain ⟨hh,hg⟩ := hloop T [] (by simp) rfl rfl
  refine ⟨fun e => hh e (mem_sortedOfferEdges u e),?_⟩
  change selectedGraph n (T.filter fun e => decide (shadowBought D' u e)) = _
  have he : (T.filter fun e => decide (shadowBought D' u e)) = S T := by
    unfold S
    apply List.filter_congr
    intro e he
    by_cases h : buy e = true
    · simp [(hh e he).mpr h,h]
    · simp [show ¬shadowBought D' u e from fun hf => h ((hh e he).mp hf),h]
  rw [he,hg]
  simp [G,T,wholeChronologicalOffers,o,List.map_map,Function.comp_def,OfferGraph,repairPaidOffer]

#print axioms exactSafeguard_fullReplay
