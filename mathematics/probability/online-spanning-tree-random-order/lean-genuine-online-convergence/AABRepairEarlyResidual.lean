import AABRepairEarlyPolicy
import AABPhysicalCount
import AABGenuineJumpPaths
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Interval Topology
noncomputable section
namespace AABFluid
open Classical
variable {n : ℕ}
set_option maxHeartbeats 1700000

theorem components_mono_reachable {G H : SimpleGraph (Fin n)}
    (h : ∀ a b, G.Reachable a b → H.Reachable a b) : components H ≤ components G := by
  let f : G.ConnectedComponent → H.ConnectedComponent :=
    ConnectedComponent.lift H.connectedComponentMk (fun _ _ hr => fun _ => ConnectedComponent.sound (h _ _ hr.reachable))
  have hs : Function.Surjective f := by
    intro c
    obtain ⟨x,rfl⟩ := (show Function.Surjective H.connectedComponentMk from Quot.mk_surjective) c
    exact ⟨G.connectedComponentMk x,rfl⟩
  exact Nat.card_le_card_of_surjective f hs

theorem physicalReplay_paid_edges_reach_early
    (K : ℕ) (hK : 1 ≤ K) (M h : ℝ) (D : Decision n) (u : RepairTape n)
    (hu : Function.Injective (fun e => (u e).1)) :
    let L := inclusiveEdgePrefix h u
    let G := (L.foldl (physicalReplayStep K M D u) (initialPartition n,⊥)).2
    let H := actualEarlyProtectedGraph h u (realEarlyBuy K M D u)
    ∀ a b, G.Reachable a b → H.Reachable a b := by
  let T := sortedOfferEdges u
  let H := actualEarlyProtectedGraph h u (realEarlyBuy K M D u)
  let upd := physicalReplayStep K M D u
  let s0 : VirtualPartition n × SimpleGraph (Fin n) := (initialPartition n,⊥)
  have hT : T.Pairwise (fun x y => (u x).1 < (u y).1) := sortedOfferEdges_strict_time u hu
  have hmarked (e : CompleteEdge n) (he : (u e).1 ≤ h) (hb : realEarlyBuy K M D u e = true) :
      H.Reachable e.val.1 e.val.2 := by
    let o := completeEdgeOffer e true
    have hmem : o ∈ (repairEarlyOffers h u (realEarlyBuy K M D u)).map PaidOffer.offer := by
      apply List.mem_map.mpr
      refine ⟨repairPaidOffer u (realEarlyBuy K M D u) e,?_,?_⟩
      · apply List.mem_map.mpr
        exact ⟨e,by simp [mem_sortedOfferEdges,he],rfl⟩
      · simp [o,repairPaidOffer,hb]
    exact stage_contains_each_cheap _ _ _ hmem rfl
  have Hfold (rest pre : List (CompleteEdge n)) (ht : T = pre ++ rest)
      (hpre : ∀ e ∈ pre, (u e).1 ≤ h)
      (hbefore : ∀ a b, (pre.foldl upd s0).2.Reachable a b → H.Reachable a b) :
      ∀ a b, ((rest.filter fun e => decide ((u e).1 ≤ h)).foldl upd (pre.foldl upd s0)).2.Reachable a b →
        H.Reachable a b := by
    induction rest generalizing pre with
    | nil => exact hbefore
    | cons e rest ih =>
      by_cases he : (u e).1 ≤ h
      · have hstep : prefixOfferEdges u (u e).1 = pre := by
          change T.filter _ = pre
          rw [ht]
          exact prefixAt_split _ pre rest e (ht ▸ hT)
        have hpool : poolPhysical K (pre.foldl upd s0).1 =
            actualVirtualReplay K M D (u e).1 u := by
          -- Apply the same verified physical/virtual step induction to the strict prefix.
          have Hfold' (l : List (CompleteEdge n)) (s : VirtualPartition n × SimpleGraph (Fin n))
              (hs : rawPhysical s.1) (hg : graphLabels s.2 s.1) (ha : s.2.IsAcyclic) :
              poolPhysical K (l.foldl upd s).1 =
                l.foldl (virtualAdvance K M D u) (poolPhysical K s.1) := by
            induction l generalizing s with
            | nil => rfl
            | cons e' l ile =>
              obtain ⟨hr,hg',ha',hp⟩ := replayStep_phys_pool K M D u s e' hs hg ha
              rw [List.foldl_cons,List.foldl_cons,ile _ hr hg' ha',hp]
          rw [actualVirtualReplay_prefix_advances,hstep,← poolPhysical_init n K hK]
          exact Hfold' _ _ (fun _ => Option.some_ne_none _) (graphLabels_initial _) isAcyclic_bot
        have hcont : ∀ a b, ((pre ++ [e]).foldl upd s0).2.Reachable a b → H.Reachable a b := by
          intro a b hab
          rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at hab
          change (physicalReplayStep K M D u (pre.foldl upd s0) e).2.Reachable a b at hab
          unfold physicalReplayStep at hab
          split at hab
          · rename_i hp
            have hb : realEarlyBuy K M D u e = true := by
              unfold physicalVirtualPay at hp
              rw [hpool] at hp
              exact decide_eq_true hp
            have he' := hmarked e he hb
            rw [reachable_iff_reflTransGen] at hab
            induction hab with
            | refl => exact .rfl
            | @tail x y _ adj ih' =>
              change (pre.foldl upd s0).2.Adj x y ∨ (singletonEdge e.val.1 e.val.2).Adj x y at adj
              rcases adj with hG|hG
              · exact ih'.trans (hbefore _ _ hG.reachable)
              · rcases singletonEdge_adj hG with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
                · exact ih'.trans he'
                · exact ih'.trans he'.symm
          · exact hbefore _ _ hab
        have hi := ih (pre ++ [e]) (by simpa [List.append_assoc] using ht)
          (by intro i hi; simp only [List.mem_append,List.mem_singleton] at hi;
              exact hi.elim (hpre i) (fun hi => hi.symm ▸ he)) hcont
        simpa [List.filter_cons,he,List.foldl_append] using hi
      · have hf : rest.filter (fun e => decide ((u e).1 ≤ h)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro j hj
          have H := (List.pairwise_cons.mp (List.pairwise_append.mp (ht ▸ hT)).2.1).1 j hj
          simp [show ¬ (u j).1 ≤ h by linarith]
        simpa [List.filter_cons,he,hf] using hbefore
  intro L G W a b
  change G.Reachable a b → H.Reachable a b
  exact Hfold T [] (by simp) (by simp) (fun a b h => (SimpleGraph.reachable_bot.mp h) ▸ .rfl) a b

#print axioms physicalReplay_paid_edges_reach_early

theorem actualEarly_residual_le_virtual (K : ℕ) (hK : 1 ≤ K) (M h : ℝ) (D : Decision n)
    (u : RepairTape n) (hu : Function.Injective (fun e => (u e).1)) :
    residual (actualEarlyProtectedGraph h u (realEarlyBuy K M D u)) ≤
      (virtualComponentCount (inclusiveVirtualReplay K M D h u):ℝ)-1 + n/(K+1:ℕ) := by
  let L := inclusiveEdgePrefix h u
  let G := (L.foldl (physicalReplayStep K M D u) (initialPartition n,⊥)).2
  let H := actualEarlyProtectedGraph h u (realEarlyBuy K M D u)
  have hGH : components H ≤ components G :=
    components_mono_reachable (physicalReplay_paid_edges_reach_early K hK M h D u hu)
  obtain ⟨B, hB, hBn⟩ := actual_virtual_replay_repair_component_bound K hK M D u h
  change components G ≤ _ at hB
  have h1 : (components H:ℝ) ≤ (virtualComponentCount (inclusiveVirtualReplay K M D h u):ℝ)+B := by
    exact_mod_cast hGH.trans hB
  have hc : (B:ℝ) ≤ (n:ℝ)/(K+1:ℕ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hh : B*(K+1) ≤ n := by simpa [Nat.mul_comm] using hBn
    exact_mod_cast hh
  unfold AABRepair.residual
  linarith

#print axioms actualEarly_residual_le_virtual
