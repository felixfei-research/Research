import AABPoissonPhysicalExpectedRepair
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1100000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSpace (SimpleGraph (Fin n)) := ⊤

def repairPaidOccurs {n : ℕ} : SimpleGraph (Fin n) → List (CheapPhysicalOffer n) →
    List (CheapPhysicalOffer n)
  | _, [] => []
  | G, z::zs => if repairOfferEligible G z then
      z::repairPaidOccurs (repairOfferMerge G z) zs else repairPaidOccurs G zs

theorem repairPaidOccurs_cost_count_graph {n : ℕ} (G : SimpleGraph (Fin n))
    (L : List (CheapPhysicalOffer n)) (c : CheapPhysicalOffer n→ℝ) :
    let W := repairPaidOccurs G L
    let R := repairChronoReplay c G L
    (W.map c).sum=R.2 ∧ components R.1+W.length=components G ∧
      R.1=G ⊔ selectedGraph n (W.map repairOfferEdge) := by
  have HH (a b : SimpleGraph (Fin n)) (L' : List (CompleteEdge n)) :
      L'.foldl (fun q e => q ⊔ singletonEdge e.val.1 e.val.2) (a⊔b) =
        a ⊔ L'.foldl (fun q e => q ⊔ singletonEdge e.val.1 e.val.2) b := by
    induction L' generalizing b with
    | nil => rfl
    | cons e es ih => simp only [List.foldl_cons,sup_assoc,ih]
  induction L generalizing G with
  | nil => simp [repairPaidOccurs,repairChronoReplay,selectedGraph]
  | cons z zs ih =>
    by_cases H : repairOfferEligible G z
    · let G' := repairOfferMerge G z
      obtain ⟨hc,hn,hg⟩ := ih G'
      have he := components_crossMerge_exact G (⟨repairOfferEdge z,H⟩ : CrossEdge G)
      change components G'+1=components G at he
      simp only [repairPaidOccurs,repairChronoReplay,if_pos H,List.map_cons,
        List.sum_cons,List.length_cons]
      refine ⟨congrArg (fun c' => c z+c') hc,?_,?_⟩
      · change components (repairChronoReplay c G' zs).1 +
          ((repairPaidOccurs G' zs).length+1) = components G
        omega
      · rw [hg]
        unfold selectedGraph G' repairOfferMerge
        simp only [List.foldl_cons,bot_sup_eq,sup_assoc]
        have H1 := HH (singletonEdge (repairOfferEdge z).val.1 (repairOfferEdge z).val.2)
          ⊥ ((repairPaidOccurs (G ⊔ singletonEdge (repairOfferEdge z).val.1
            (repairOfferEdge z).val.2) zs).map repairOfferEdge)
        rw [sup_bot_eq] at H1
        rw [H1]
    · simpa only [repairPaidOccurs,repairChronoReplay,if_neg H] using ih G

theorem repairPaidOccurs_mem_iff_prefix {n : ℕ} (G : SimpleGraph (Fin n))
    (L : List (CheapPhysicalOffer n)) (z : CheapPhysicalOffer n)
    (hL : L.Pairwise (fun x y => x.1 < y.1)) :
    z ∈ repairPaidOccurs G L ↔ z ∈ L ∧
      repairOfferEligible ((repairChronoReplay (fun w => w.2.2) G
        (L.filter (fun w => w.1<z.1))).1) z := by
  induction L generalizing G with
  | nil => simp [repairPaidOccurs]
  | cons w W ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hL
    by_cases e : z=w
    · subst w
      have hnot : z∉W := fun hh => (lt_irrefl _ (ha _ hh))
      have Hempty : W.filter (fun w => w.1<z.1)=[] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro w hw
        obtain ⟨h1,h2⟩ := List.mem_filter.mp hw
        exact (ha w h1).not_gt (of_decide_eq_true h2)
      by_cases H : repairOfferEligible G z
      · simp [repairPaidOccurs,repairChronoReplay,Hempty,H]
      · simp [repairPaidOccurs,repairChronoReplay,Hempty,H,hnot,ih G hb]
    · by_cases hz : z∈W
      · have hlt := ha z hz
        by_cases H : repairOfferEligible G w
        · simp [repairPaidOccurs,repairChronoReplay,e,hz,hlt,H,ih (repairOfferMerge G w) hb]
        · simp [repairPaidOccurs,repairChronoReplay,e,hz,hlt,H,ih G hb]
      · by_cases H : repairOfferEligible G w
        · simp [repairPaidOccurs,e,hz,H,ih (repairOfferMerge G w) hb]
        · simp [repairPaidOccurs,e,hz,H,ih G hb]

theorem repairPhysicalPastList_strictClock {n : ℕ} (hn : 0<n) {η t : ℝ} (ht : t<1)
    (p : UnboundedPoissonTape n) (hp : ∀ j (i : Fin (p j).1),0≤((p j).2 i).2.2)
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1)) :
    (poissonChronologicalOffers (physicalRepairPastSet hn (η:=η) ht p hp)).Pairwise
      (fun x y => x.1<y.1) := by
  let S := physicalRepairPastSet hn (η:=η) ht p hp
  let L := poissonChronologicalOffers S
  have HS : L.Pairwise poissonChronoLe := Finset.sort_sorted _ _
  have HN : L.Nodup := Finset.sort_nodup _ _
  change L.Pairwise _
  rw [List.pairwise_iff_get] at HS ⊢
  intro i j hij
  have hle := poisson_chrono_le_clock (HS i j hij)
  refine lt_of_le_of_ne hle ?_
  intro he
  have hi := (physicalRepairPastSet_mem hn ht p hp _).mp ((Finset.mem_sort _).mp (List.get_mem L i))
  have hj := (physicalRepairPastSet_mem hn ht p hp _).mp ((Finset.mem_sort _).mp (List.get_mem L j))
  obtain ⟨a,ha⟩ := hi.2.2
  obtain ⟨b,hb⟩ := hj.2.2
  have hab : a=b := hclock (by rw [← ha,← hb] at he; exact he)
  have het : L.get i = L.get j := ha.symm.trans ((congrArg (rawPhysicalRepairAtom p) hab).trans hb)
  exact (ne_of_lt hij) ((List.nodup_iff_injective_get.mp HN) het)

theorem actual_combined_late_paid_iff {n K : ℕ} (hn : 0<n) {η t : ℝ} (hη : 0<η) (ht : t<1)
    (M : ℝ) (A : PoissonVirtualRule n) (hA : TapeMeasurablePoissonRule A)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    {D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)} (hd : Measurable D)
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s)
    (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1),0≤((p j).2 i).2.2)
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1))
    (i : Σ j : ℕ, Fin (p j).1)
    (ht' : 1-η≤(rawPhysicalRepairAtom p i).1) :
    let z := rawPhysicalRepairAtom p i
    let E := D (earlyCheapHistoryCount (1-η) M code hc (poissonStrictPastCounts (1-η) p))
    let G := decodedCheapGraph K (1-η) M A E
    let L := poissonChronologicalOffers (physicalRepairPastSet hn (η:=η) ht p hp)
    z ∈ repairPaidOccurs G L ↔
      z.1<t ∧ (actualCombinedPoissonRule K η M A hA code hc D hd).accepts z p = true := by
  let z := rawPhysicalRepairAtom p i
  let E := D (earlyCheapHistoryCount (1-η) M code hc (poissonStrictPastCounts (1-η) p))
  let G := decodedCheapGraph K (1-η) M A E
  let S := physicalRepairPastSet hn (η:=η) ht p hp
  let L := poissonChronologicalOffers S
  change z∈repairPaidOccurs G L ↔ _
  rw [repairPaidOccurs_mem_iff_prefix G L z (repairPhysicalPastList_strictClock hn ht p hp hclock)]
  have Hmem : z∈L ↔ z∈physicalRepairAcceptWindow n η ∧ z.1<t := by
    unfold L poissonChronologicalOffers S
    rw [Finset.mem_sort,physicalRepairPastSet_mem]
    exact and_congr_right (fun _ => ⟨And.left,fun h => ⟨h,⟨i,rfl⟩⟩⟩)
  rw [Hmem]
  constructor
  · rintro ⟨⟨hZ,hT⟩,hsel⟩
    refine ⟨hT,?_⟩
    have hpast : physicalRepairPastSet hn (η:=η) (hT.trans ht) p hp =
        S.filter (fun y => y.1<z.1) := by
      ext y
      simp only [S,physicalRepairPastSet_mem,Finset.mem_filter]
      exact ⟨fun H => ⟨⟨H.1,H.2.1.trans hT,H.2.2⟩,H.2.1⟩,
        fun H => ⟨H.1.1,H.2,H.1.2.2⟩⟩
    let s := actualRepairStrictPastTape η z.1 p
    have HL := actualRepairStrictPastTape_exact_chronological hn hη (hT.trans ht) p hp hclock
    change List.ofFn (s.2 ∘ Tuple.sort (Prod.fst ∘ s.2)) = _ at HL
    rw [hpast,poisson_chrono_filter] at HL
    have HC : ∀ w∈(L.filter (fun w => w.1<z.1)),w.1<1 :=
      fun w hw => (of_decide_eq_true (List.mem_filter.mp hw).2).trans (hT.trans ht)
    have H := actualCombinedPoissonRule_late K η M A hA code hc D hd hD p z ht'
      (repairStrictPastAtom_log_distinct_of_global hη hclock z.1)
    dsimp only at H
    rw [HL,← (repairChronoReplay_log_exact hn hη G _ HC).1] at H
    exact H.mpr ⟨hZ,hsel⟩
  · rintro ⟨hT,hsel⟩
    have hpast : physicalRepairPastSet hn (η:=η) (hT.trans ht) p hp =
        S.filter (fun y => y.1<z.1) := by
      ext y
      simp only [S,physicalRepairPastSet_mem,Finset.mem_filter]
      exact ⟨fun H => ⟨⟨H.1,H.2.1.trans hT,H.2.2⟩,H.2.1⟩,
        fun H => ⟨H.1.1,H.2,H.1.2.2⟩⟩
    let s := actualRepairStrictPastTape η z.1 p
    have HL := actualRepairStrictPastTape_exact_chronological hn hη (hT.trans ht) p hp hclock
    change List.ofFn (s.2 ∘ Tuple.sort (Prod.fst ∘ s.2)) = _ at HL
    rw [hpast,poisson_chrono_filter] at HL
    have HC : ∀ w∈(L.filter (fun w => w.1<z.1)),w.1<1 :=
      fun w hw => (of_decide_eq_true (List.mem_filter.mp hw).2).trans (hT.trans ht)
    have H := actualCombinedPoissonRule_late K η M A hA code hc D hd hD p z ht'
      (repairStrictPastAtom_log_distinct_of_global hη hclock z.1)
    dsimp only at H
    rw [HL,← (repairChronoReplay_log_exact hn hη G _ HC).1] at H
    obtain ⟨hZ,hsel'⟩ := H.mp hsel
    exact ⟨⟨hZ,hT⟩,hsel'⟩

theorem repairPaidOccurs_append {n : ℕ} (G : SimpleGraph (Fin n))
    (L W : List (CheapPhysicalOffer n)) (c : CheapPhysicalOffer n→ℝ) :
    repairPaidOccurs G (L++W) =
      repairPaidOccurs G L ++ repairPaidOccurs (repairChronoReplay c G L).1 W := by
  induction L generalizing G with
  | nil => rfl
  | cons z zs ih =>
    by_cases H : repairOfferEligible G z
    · simp [repairPaidOccurs,repairChronoReplay,H,ih]
    · simp [repairPaidOccurs,repairChronoReplay,H,ih]

theorem repairPaidOccurs_connected {n : ℕ} (G : SimpleGraph (Fin n))
    (L : List (CheapPhysicalOffer n)) (h : G.Connected) :
    repairPaidOccurs G L=[] := by
  induction L with
  | nil => rfl
  | cons z zs ih =>
    have he : ¬repairOfferEligible G z := not_not_intro (h _ _)
    simp [repairPaidOccurs,he,ih]

theorem actual_combined_completed_late_ledger {n K : ℕ} (hn : 0<n) {η t : ℝ} (hη : 0<η) (ht : t<1)
    (M : ℝ) (A : PoissonVirtualRule n) (hA : TapeMeasurablePoissonRule A)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    {D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)} (hd : Measurable D)
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s)
    (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1),0≤((p j).2 i).2.2)
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1))
    (i : Σ j : ℕ, Fin (p j).1)
    (ht' : 1-η≤(rawPhysicalRepairAtom p i).1) (h1 : (rawPhysicalRepairAtom p i).1<1) :
    let z := rawPhysicalRepairAtom p i
    let E := D (earlyCheapHistoryCount (1-η) M code hc (poissonStrictPastCounts (1-η) p))
    let G := decodedCheapGraph K (1-η) M A E
    let L := poissonChronologicalOffers (physicalRepairPastSet hn (η:=η) ht p hp)
    (repairChronoReplay (fun z => z.2.2) G L).1.Connected →
      (z ∈ repairPaidOccurs G L ↔
        (actualCombinedPoissonRule K η M A hA code hc D hd).accepts z p = true) := by
  dsimp only
  intro hG
  let z := rawPhysicalRepairAtom p i
  let tt := (max t z.1+1)/2
  have hlt : max t z.1<1 := max_lt ht h1
  have ht1 : tt<1 := by dsimp [tt]; linarith
  have hmid : max t z.1 < tt := by
    unfold tt
    apply (lt_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    linarith only [hlt]
  have h1t : t≤tt := (le_max_left t z.1).trans hmid.le
  have hzt : z.1<tt := (le_max_right t z.1).trans_lt hmid
  obtain ⟨B,HB,_⟩ := actual_physical_repair_horizon_prefix hn (η:=η) ht ht1 h1t p hp
  have H := actual_combined_late_paid_iff (K:=K) hn hη ht1 M A hA hc hd hD p hp hclock i ht'
  dsimp only at H
  rw [HB,repairPaidOccurs_append _ _ _ (fun z => z.2.2),
    repairPaidOccurs_connected _ _ hG,List.append_nil] at H
  exact H.trans (and_iff_right hzt)

#print axioms actual_combined_completed_late_ledger
#print axioms actual_combined_late_paid_iff
#print axioms repairPaidOccurs_cost_count_graph
#print axioms repairPaidOccurs_mem_iff_prefix
end AABFluid
