import AABPoissonEarlyPaymentLedger
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1600000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

theorem repairPaidOccurs_sublist {n : ℕ} (G : SimpleGraph (Fin n))
    (L : List (CheapPhysicalOffer n)) : (repairPaidOccurs G L).Sublist L := by
  induction L generalizing G with
  | nil => exact List.Sublist.slnil
  | cons z L ih =>
    by_cases H : repairOfferEligible G z
    · simpa [repairPaidOccurs,H] using (ih (repairOfferMerge G z)).cons_cons z
    · simpa [repairPaidOccurs,H] using (ih G).cons z

theorem components_connected_exact {n : ℕ} (G : SimpleGraph (Fin n)) (h : G.Connected) :
    components G=1 := by
  letI : Nonempty (Fin n) := h.nonempty
  letI : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk (Classical.choice inferInstance)⟩
  letI : Subsingleton G.ConnectedComponent := ⟨fun a b => by
    induction a using Quot.ind with
    | mk u =>
      induction b using Quot.ind with
      | mk v => exact Quot.sound (h u v)⟩
  exact Nat.card_unique

theorem selectedGraph_append_exact {n : ℕ} (L R : List (CompleteEdge n)) :
    selectedGraph n (L++R) = selectedGraph n L ⊔ selectedGraph n R := by
  have H (R : List (CompleteEdge n)) (B C : SimpleGraph (Fin n)) :
      R.foldl (fun q e => q⊔singletonEdge e.val.1 e.val.2) (B⊔C) =
      B⊔R.foldl (fun q e => q⊔singletonEdge e.val.1 e.val.2) C := by
    induction R generalizing C with
    | nil => rfl
    | cons e R ih => simp only [List.foldl_cons,sup_assoc,ih]
  unfold selectedGraph
  rw [List.foldl_append,← H]
  rw [sup_bot_eq]

theorem unrestricted_selected_graph_from_exact_ledger {n : ℕ} (h : ℝ)
    (A : PoissonCountCausalRule n) (p : UnboundedPoissonTape n)
    (L : List (CheapPhysicalOffer n))
    (hR : ∀ x∈L, x∈Set.range (rawPhysicalRepairAtom p))
    (hsel : ∀ i : Σ j : ℕ, Fin (p j).1, unrestrictedDecision h A p i.1 i.2=true ↔
      rawPhysicalRepairAtom p i ∈ L) :
    unrestrictedGraph h A p = selectedGraph n (L.map repairOfferEdge) := by
  unfold unrestrictedGraph
  apply le_antisymm
  · apply iSup_le
    intro j
    apply iSup_le
    intro i
    by_cases H : unrestrictedDecision h A p j i=true
    · rw [if_pos H]
      have HM := (hsel ⟨j,i⟩).mp H
      have H1 : [(repairOfferEdge (rawPhysicalRepairAtom p ⟨j,i⟩))] ⊆ L.map repairOfferEdge := by
        intro x hx
        simp only [List.mem_singleton] at hx
        subst x
        exact List.mem_map_of_mem HM
      simpa [selectedGraph,repairOfferEdge,rawPhysicalRepairAtom,shiftedPoissonOffer] using selectedGraph_le_of_mem _ _ H1
    · simp [H]
  · have H (W : List (CompleteEdge n)) (hW : ∀ e∈W,e∈L.map repairOfferEdge) :
      selectedGraph n W ≤ unrestrictedGraph h A p := by
      induction W with
      | nil => simp [selectedGraph]
      | cons e W ih =>
        have he := hW e List.mem_cons_self
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he
        obtain ⟨⟨j,i⟩,rfl⟩ := hR z hz
        have hb := (hsel ⟨j,i⟩).mpr hz
        have H0 : singletonEdge ((p j).2 i).2.1.val.1 ((p j).2 i).2.1.val.2 ≤ unrestrictedGraph h A p := by
          unfold unrestrictedGraph
          apply le_iSup_of_le j
          apply le_iSup_of_le i
          rw [if_pos hb]
        rw [show (repairOfferEdge (rawPhysicalRepairAtom p ⟨j,i⟩)::W) =
          [repairOfferEdge (rawPhysicalRepairAtom p ⟨j,i⟩)]++W from rfl,selectedGraph_append_exact]
        refine sup_le ?_ (ih (fun e he => hW e (List.mem_cons_of_mem _ he)))
        simpa [selectedGraph,repairOfferEdge,rawPhysicalRepairAtom,shiftedPoissonOffer] using H0
    exact H _ (fun _ h => h)

theorem actual_combined_poisson_accounting_at_tree {n K : ℕ} (hn : 0<n) (hK : 1≤K)
    {η t : ℝ} (hη : 0<η) (ht : t<1)
    (M : ℝ) (A : PoissonVirtualRule n) (hA : TapeMeasurablePoissonRule A)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    {D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)} (hd : Measurable D)
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s)
    (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1), (j:ℝ)<(shiftedPoissonOffer j ((p j).2 i)).2.2)
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1))
    (h1 : ∀ j (i : Fin (p j).1), ((p j).2 i).1<1) :
    let S := D (earlyCheapHistoryCount (1-η) M code hc (poissonStrictPastCounts (1-η) p))
    let G := decodedCheapGraph K (1-η) M A S
    let hp0 : ∀ j (i : Fin (p j).1),0≤((p j).2 i).2.2 := by
      intro j i
      have H := hp j i
      change (j:ℝ)<(j:ℝ)+((p j).2 i).2.2 at H
      linarith
    let L := poissonChronologicalOffers (physicalRepairPastSet hn (η:=η) ht p hp0)
    let W := repairChronoReplay (fun z => z.2.2) G L
    let B := actualCombinedPoissonRule K η M A hA code hc D hd
    W.1.IsTree →
      (unrestrictedGraph 1 B p).IsTree ∧ unrestrictedNumber 1 B p = ((n-1:ℕ):ℝ≥0∞) ∧
      unrestrictedSpend 1 B p = ENNReal.ofReal (poissonPaid K M A S) + ENNReal.ofReal W.2 := by
  let h := 1-η
  let S := D (earlyCheapHistoryCount h M code hc (poissonStrictPastCounts h p))
  let G := decodedCheapGraph K h M A S
  have hp0 (j : ℕ) (i : Fin (p j).1) : 0≤((p j).2 i).2.2 := by
    have H := hp j i
    change (j:ℝ)<(j:ℝ)+((p j).2 i).2.2 at H
    linarith
  let R := physicalRepairPastSet hn (η:=η) ht p hp0
  let L := poissonChronologicalOffers R
  let W := repairChronoReplay (fun z => z.2.2) G L
  let B := actualCombinedPoissonRule K η M A hA code hc D hd
  change W.1.IsTree → _
  intro htree
  let U := decodedEarlyPaidOccurs K h M A S
  let V := repairPaidOccurs G L
  have hE (z : CheapPhysicalOffer n) :
      z∈List.ofFn S.2 ↔ z∈earlyCheapRegion n h M ∧ z.1<h ∧ z∈Set.range (rawPhysicalRepairAtom p) :=
    actualCheapDecoded_members h M h p hp hclock hc hD z
  have hU {z : CheapPhysicalOffer n} (hz : z∈U) := (hE z).mp (List.mem_filter.mp hz).1
  have hV {z : CheapPhysicalOffer n} (hz : z∈V) :=
    (physicalRepairPastSet_mem hn ht p hp0 z).mp
      ((Finset.mem_sort _).mp ((repairPaidOccurs_sublist G L).subset hz))
  have hFull (i : Σ j : ℕ, Fin (p j).1) :
      unrestrictedDecision 1 B p i.1 i.2=true ↔ rawPhysicalRepairAtom p i∈U++V := by
    let z := rawPhysicalRepairAtom p i
    have hz1 : z.1<1 := h1 i.1 i.2
    rw [List.mem_append]
    unfold unrestrictedDecision
    change (decide (z.1<1) && B.accepts z p)=true ↔ _
    simp only [decide_eq_true hz1,Bool.true_and]
    by_cases hz : z.1<h
    · have hnot : z∉V := fun hh => (hV hh).1.1.not_gt hz
      rw [or_iff_left hnot]
      exact (actual_combined_early_paid_iff (K:=K) (η:=η) M A hA hc hd hD p hp hclock i hz).symm
    · have hnot : z∉U := fun hh => hz (hU hh).2.1
      rw [or_iff_right hnot]
      exact (actual_combined_completed_late_ledger (K:=K) hn hη ht M A hA hc hd hD p hp0 hclock i
        (le_of_not_gt hz) hz1 htree.1).symm
  have hSup (x : CheapPhysicalOffer n) (hx : x∈U++V) : x∈Set.range (rawPhysicalRepairAtom p) := by
    rcases List.mem_append.mp hx with H|H
    · exact (hU H).2.2
    · exact (hV H).2.2
  let s := actualCheapPastTape h M h p
  let σ := Tuple.sort (Prod.fst ∘ s.2)
  have HS : S=⟨s.1,s.2 ∘ σ⟩ := actual_combined_early_snapshot_eventwise h M h p hc D hD hclock
  have HSt : StrictMono (Prod.fst ∘ S.2) := by
    rw [HS]
    exact (Tuple.monotone_sort (Prod.fst ∘ s.2)).strictMono_of_injective
      ((actualCheapPastAtom_distinct hclock).comp ((Fintype.equivFin _).symm.injective.comp σ.injective))
  have HSg (i : Fin S.1) : S.2 i ∈ earlyCheapRegion n h M :=
    ((hE _).mp (List.mem_ofFn.mpr ⟨i,rfl⟩)).1
  have hUn : U.Nodup := (List.nodup_ofFn_ofInjective (HSt.injective.of_comp)).filter _
  have hVn : V.Nodup := (repairPaidOccurs_sublist G L).nodup (Finset.sort_nodup _ _)
  have nd : (U++V).Nodup := List.nodup_append.mpr
    ⟨hUn,hVn,fun z hzU w hzV e => by
      subst w
      exact (hV hzV).1.1.not_gt (hU hzU).2.1⟩
  have hLedger := unrestrictedSpending_from_exact_ledger 1 B p hclock (U++V) nd hSup hFull
  have hGraph := unrestricted_selected_graph_from_exact_ledger 1 B p (U++V) hSup hFull
  obtain ⟨hcost,hcount,hgraph⟩ := repairPaidOccurs_cost_count_graph G L (fun z => z.2.2)
  have hEarlyCount : components G+U.length=n :=
    decodedCheapGraph_payment_count K hK h M A S HSg HSt
  have hFinalCount : components W.1=1 := components_connected_exact _ htree.1
  have hLen : (U++V).length=n-1 := by
    rw [List.length_append]
    change components W.1+V.length=components G at hcount
    omega
  have hmerge : unrestrictedGraph 1 B p=W.1 := by
    rw [hGraph,List.map_append,selectedGraph_append_exact]
    exact hgraph.symm
  refine ⟨hmerge.symm ▸ htree,hLedger.2.trans (by rw [hLen]),?_⟩
  rw [hLedger.1,List.map_append,List.sum_append]
  have hConv (Q : List (CheapPhysicalOffer n)) (H : ∀ z∈Q,0≤z.2.2) :
      (Q.map (fun z => ENNReal.ofReal z.2.2)).sum=ENNReal.ofReal ((Q.map (fun z => z.2.2)).sum) := by
    induction Q with
    | nil => simp
    | cons z Q ih =>
      simp only [List.map_cons,List.sum_cons,ih (fun w hw => H w (List.mem_cons_of_mem _ hw))]
      rw [ENNReal.ofReal_add (H z List.mem_cons_self)]
      exact List.sum_nonneg (fun x hx => by
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
        exact H w (List.mem_cons_of_mem _ hw))
  rw [hConv U (fun z hz => (hU hz).1.2.1.le),hConv V (fun z hz => (hV hz).1.2.2.1.le)]
  rw [decodedEarlyPaidOccurs_cost_exact h M A S HSg,hcost]

theorem actual_combined_poisson_admissible_and_spend {n K : ℕ} (hn : 2≤n) (hK : 1≤K)
    {η : ℝ} (hη : 0<η) (hη1 : η<1)
    (M : ℝ) (A : PoissonVirtualRule n) (hA : TapeMeasurablePoissonRule A)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    {D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)} (hd : Measurable D)
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s) :
    let E := D ∘ earlyCheapHistoryCount (1-η) M code hc
    let G := decodedCheapGraph K (1-η) M A ∘ E
    let B := actualCombinedPoissonRule K η M A hA code hc D hd
    unrestrictedAdmissible hn 1 B ∧
      (∀ᵐ p ∂unboundedPoissonTapeLaw n hn,
        unrestrictedSpend 1 B p = ENNReal.ofReal (poissonPaid K M A (E (poissonStrictPastCounts (1-η) p))) +
          (⨆ k : ℕ,ENNReal.ofReal (physicalRepairObservedOutcome η code hc D G (k+1) p).2)) := by
  let E := D ∘ earlyCheapHistoryCount (1-η) M code hc
  let G := decodedCheapGraph K (1-η) M A ∘ E
  let B := actualCombinedPoissonRule K η M A hA code hc D hd
  have hE := actual_combined_poisson_late_horizon_reaches_tree hn hK hη hη1 M A hA hc hd hD
  have H : ∀ᵐ p ∂unboundedPoissonTapeLaw n hn,
    (unrestrictedGraph 1 B p).IsTree ∧ unrestrictedNumber 1 B p = ((n-1:ℕ):ℝ≥0∞) ∧
    unrestrictedSpend 1 B p = ENNReal.ofReal (poissonPaid K M A (E (poissonStrictPastCounts (1-η) p))) +
      (⨆ k : ℕ,ENNReal.ofReal (physicalRepairObservedOutcome η code hc D G (k+1) p).2) := by
    filter_upwards [hE,unbounded_poisson_global_clock_distinct hn,unboundedPoissonTape_shifted_support hn,
      unbounded_poisson_no_deterministic_clocks hn (fun _ => 1)] with p hE hclock hs h1
    obtain ⟨T,hT⟩ := hE
    have hp0 (j : ℕ) (i : Fin (p j).1) : 0≤((p j).2 i).2.2 := by
      have H := (hs j i).2.1
      change (j:ℝ)<(j:ℝ)+((p j).2 i).2.2 at H
      linarith
    have hp1 (j : ℕ) (i : Fin (p j).1) : ((p j).2 i).1<1 :=
      lt_of_le_of_ne (hs j i).1.2 (h1 0 j i)
    let t (k : ℕ) := physicalLateTime η (k+1)
    let X (k : ℕ) := physicalRepairObservedOutcome η code hc D G (k+1) p
    let R (k : ℕ) := repairChronoReplay (fun z => z.2.2) (G (poissonStrictPastCounts (1-η) p))
      (poissonChronologicalOffers (physicalRepairPastSet (by omega : 0<n) (η:=η)
        (physicalLateTime_lt_one hη (k+1)) p hp0))
    have HX (k : ℕ) : X k = R k := by
      unfold X R physicalRepairObservedOutcome
      have H0 := physical_native_outcome_eq_actual_replay (by omega : 0<n) hη
        (physicalLateTime_lt_one hη ((k+1:ℕ):ℝ)) p hp0 hclock hc D hD
        (G (poissonStrictPastCounts (1-η) p))
      simpa only [Nat.cast_add,Nat.cast_one] using H0
    have hTree : (R T).1.IsTree := (HX T) ▸ hT
    have HA := actual_combined_poisson_accounting_at_tree (by omega : 0<n) hK hη
      (physicalLateTime_lt_one hη ((T:ℝ)+1)) M A hA hc hd hD p (fun j i => (hs j i).2.1) hclock hp1 hTree
    refine ⟨HA.1,HA.2.1,?_⟩
    have Hsup : (⨆ k : ℕ, ENNReal.ofReal (X k).2)=ENNReal.ofReal (R T).2 := by
      refine le_antisymm (iSup_le fun k => ?_) ((HX T) ▸ le_iSup (fun j => ENNReal.ofReal (X j).2) T)
      rw [HX]
      apply ENNReal.ofReal_le_ofReal
      by_cases hkt : k≤T
      · exact actual_physical_repair_replay_monotone (by omega : 0<n) hη _ p hp0
          (by exact_mod_cast (Nat.add_le_add_right hkt 1))
      · have H0 : (R k)=(R T) := actual_physical_repair_stable_after_connected (by omega : 0<n) hη _ p hp0
          ((T:ℝ)+1) ((k:ℝ)+1) (by exact_mod_cast (Nat.add_le_add_right (le_of_not_ge hkt) 1)) hTree.1
        rw [H0]
    change unrestrictedSpend 1 B p = _ + ⨆ k : ℕ, ENNReal.ofReal (X k).2
    rw [Hsup]
    exact HA.2.2
  exact ⟨H.mono (fun _ h => ⟨h.1,h.2.1⟩),H.mono (fun _ h => h.2.2)⟩

#print axioms actual_combined_poisson_admissible_and_spend
#print axioms actual_combined_poisson_accounting_at_tree
end AABFluid
