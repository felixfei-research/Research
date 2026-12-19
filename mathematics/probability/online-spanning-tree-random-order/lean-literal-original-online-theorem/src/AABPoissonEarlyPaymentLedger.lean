import AABPoissonLatePaymentLedger
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1300000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

def decodedEarlyPaidOccurs {n : ℕ} (K : ℕ) (h M : ℝ) (A : PoissonVirtualRule n)
    (s : PoissonRectangleSample (CheapPhysicalOffer n)) :=
  (List.ofFn s.2).filter (fun z => decodedCheapBuy K h M A (z,s))

theorem actualCheapPastTape_members {n : ℕ} (h M t : ℝ) (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1), (j:ℝ)<(shiftedPoissonOffer j ((p j).2 i)).2.2)
    {z : CheapPhysicalOffer n} :
    z∈List.ofFn (actualCheapPastTape h M t p).2 ↔
      z∈earlyCheapRegion n h M ∧ z.1<t ∧ z∈Set.range (rawPhysicalRepairAtom p) := by
  let E := Fintype.equivFin (actualCheapPastIndex h M t p)
  constructor
  · intro hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    let u := E.symm i
    exact ⟨u.2.property.1,u.2.property.2,⟨u.1.val,u.2.val⟩,rfl⟩
  · rintro ⟨hz,ht,i,rfl⟩
    have hB : (i.1:ℝ) < (M:ℝ)/n := (hp i.1 i.2).trans_le hz.2.2
    have hcap : i.1 < ⌈M/n⌉₊+1 := by
      have hh : (i.1:ℝ) ≤ (⌈M/n⌉₊:ℝ) := hB.le.trans (Nat.le_ceil _)
      have hN : i.1≤⌈M/n⌉₊ := by exact_mod_cast hh
      omega
    let k : actualCheapPastIndex h M t p := ⟨⟨i.1,hcap⟩,⟨i.2,hz,ht⟩⟩
    apply List.mem_ofFn.mpr
    refine ⟨E k,?_⟩
    change actualCheapPastAtom (E.symm (E k)) = _
    rw [E.symm_apply_apply]
    rfl

theorem actualCheapDecoded_members {n : ℕ} (h M t : ℝ) (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1), (j:ℝ)<(shiftedPoissonOffer j ((p j).2 i)).2.2)
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1))
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    {D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)}
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s) (z : CheapPhysicalOffer n) :
    z ∈ List.ofFn (D (earlyCheapHistoryCount h M code hc (poissonStrictPastCounts t p))).2 ↔
      z∈earlyCheapRegion n h M ∧ z.1<t ∧ z∈Set.range (rawPhysicalRepairAtom p) := by
  rw [actual_combined_early_snapshot_eventwise h M t p hc D hD hclock,
    ← actualCheapPastTape_members h M t p hp]
  let s := actualCheapPastTape h M t p
  let σ := Tuple.sort (Prod.fst ∘ s.2)
  change z∈List.ofFn (s.2 ∘ σ) ↔ z∈List.ofFn s.2
  simp only [List.mem_ofFn,Function.comp_apply]
  exact ⟨fun ⟨i,hi⟩ => ⟨σ i,hi⟩,fun ⟨i,hi⟩ => ⟨σ.symm i,by simpa only [σ.apply_symm_apply] using hi⟩⟩

theorem actual_combined_early_paid_iff {n K : ℕ} {η : ℝ}
    (M : ℝ) (A : PoissonVirtualRule n) (hA : TapeMeasurablePoissonRule A)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    {D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)} (hd : Measurable D)
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s)
    (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1), (j:ℝ)<(shiftedPoissonOffer j ((p j).2 i)).2.2)
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1))
    (i : Σ j : ℕ, Fin (p j).1)
    (ht : (rawPhysicalRepairAtom p i).1<1-η) :
    let z := rawPhysicalRepairAtom p i
    let S := D (earlyCheapHistoryCount (1-η) M code hc (poissonStrictPastCounts (1-η) p))
    z ∈ decodedEarlyPaidOccurs K (1-η) M A S ↔
      (actualCombinedPoissonRule K η M A hA code hc D hd).accepts z p = true := by
  let z := rawPhysicalRepairAtom p i
  let h := 1-η
  let S := D (earlyCheapHistoryCount h M code hc (poissonStrictPastCounts h p))
  let R := D (earlyCheapHistoryCount h M code hc (poissonStrictPastCounts z.1 p))
  have H : strictMarkedHistory Prod.fst R.2 z.1 = strictMarkedHistory Prod.fst S.2 z.1 := by
    have H' {q : PoissonRectangleSample (CheapPhysicalOffer n)} {w : CheapPhysicalOffer n} :
        w∈strictMarkedHistory Prod.fst q.2 z.1 ↔ w∈List.ofFn q.2 ∧ w.1<z.1 := by
      simp only [strictMarkedHistory,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_ofFn]
      exact ⟨fun ⟨i,hi,e⟩ => ⟨⟨i,e⟩,e ▸ hi⟩,fun ⟨⟨i,e⟩,hi⟩ => ⟨i,by rwa [e],e⟩⟩
    ext w
    rw [H',H',actualCheapDecoded_members h M z.1 p hp hclock hc hD,
      actualCheapDecoded_members h M h p hp hclock hc hD]
    exact ⟨fun ⟨⟨a,b,c⟩,e⟩ => ⟨⟨a,b.trans ht,c⟩,e⟩,
      fun ⟨⟨a,b,c⟩,e⟩ => ⟨⟨a,e,c⟩,e⟩⟩
  change z∈decodedEarlyPaidOccurs K h M A S ↔ _
  unfold decodedEarlyPaidOccurs actualCombinedPoissonRule
  simp only [PoissonCountCausalRule.accepts,ht,if_pos,List.mem_filter]
  change (z∈List.ofFn S.2 ∧ decodedCheapBuy K h M A (z,S)=true) ↔ decodedCheapBuy K h M A (z,R)=true
  unfold decodedCheapBuy
  simp only [decide_eq_true_eq,H,ht,true_and]
  refine ⟨And.right,fun hz => ⟨?_,hz⟩⟩
  apply (actualCheapDecoded_members h M h p hp hclock hc hD z).mpr
  refine ⟨⟨ht,?_⟩,ht,⟨i,rfl⟩⟩
  have Hpos := hz.2
  unfold poissonPriceScore at Hpos
  dsimp only at Hpos
  split at Hpos
  · exact ‹_ ∧ _ ∧ _›.1
  · exact (lt_irrefl _ Hpos).elim

theorem decodedEarlyPaidOccurs_cost_exact {n K : ℕ} (h M : ℝ) (A : PoissonVirtualRule n)
    (s : PoissonRectangleSample (CheapPhysicalOffer n)) (hs : ∀ i : Fin s.1,s.2 i∈earlyCheapRegion n h M) :
    ((decodedEarlyPaidOccurs K h M A s).map (fun z => z.2.2)).sum = poissonPaid K M A s := by
  let buy (z : CheapPhysicalOffer n) := decodedCheapBuy K h M A (z,s)
  let c (z : CheapPhysicalOffer n) := if buy z then z.2.2 else 0
  have H (L : List (CheapPhysicalOffer n)) : ((L.filter buy).map (fun z => z.2.2)).sum = (L.map c).sum := by
    induction L with
    | nil => rfl
    | cons z zs ih =>
      cases hB : buy z <;> simp [c,hB,ih]
  unfold decodedEarlyPaidOccurs poissonPaid
  rw [H,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  have ht := (hs i).1
  let z := s.2 i
  let v := strictMarkedHistory Prod.fst s.2 z.1
  change (if buy z then z.2.2 else 0)=poissonPriceScore K M A z v
  have hn : 0<z.2.2 := (hs i).2.1
  unfold buy decodedCheapBuy
  dsimp only
  rw [show s.2 i = z from rfl] at ht
  change (if decide (z.1<h ∧ 0<poissonPriceScore K M A z v) then z.2.2 else 0)=_
  unfold poissonPriceScore
  dsimp only
  split
  · simp [ht,hn]
  · simp

theorem indexed_poisson_ledger_tsum {I X : Type*} (z : I→X) (hi : Injective z)
    (L : List X) (hL : L.Nodup) (hR : ∀ x∈L, x∈Set.range z)
    (buy : I→Bool) (hbuy : ∀ i, buy i=true ↔ z i∈L) (c : X→ℝ≥0∞) :
    (∑' i, if buy i then c (z i) else 0) = (L.map c).sum := by
  have hex (k : Fin L.length) : ∃ i, z i=L.get k := hR _ (List.get_mem _ _)
  choose a ha using hex
  have hA : Injective a := by
    intro j k hj
    apply List.nodup_iff_injective_get.mp hL
    rw [← ha,← ha,hj]
  let E : Fin L.length ↪ I := ⟨a,hA⟩
  have hmem (i : I) : i∈Finset.univ.map E ↔ buy i=true := by
    rw [hbuy,Finset.mem_map]
    constructor
    · rintro ⟨k,_,rfl⟩
      rw [show z (E k)=L.get k from ha k]
      exact List.get_mem _ _
    · intro H
      obtain ⟨k,hk⟩ := List.mem_iff_get.mp H
      exact ⟨k,Finset.mem_univ _,hi ((ha k).trans hk)⟩
  rw [tsum_eq_sum (s:=Finset.univ.map E) (fun i hi => by
    have hn : ¬ buy i=true := fun h => hi ((hmem i).mpr h)
    simp [hn])]
  rw [Finset.sum_map]
  have hs (k : Fin L.length) : (if buy (E k) then c (z (E k)) else 0)=c (L.get k) := by
    have hb := (hmem (E k)).mp (Finset.mem_map.mpr ⟨k,Finset.mem_univ _,rfl⟩)
    rw [if_pos hb,show z (E k)=L.get k from ha k]
  simp_rw [hs]
  rw [← List.sum_ofFn]
  change (List.ofFn (c ∘ L.get)).sum = _
  rw [← List.map_ofFn,List.ofFn_get]

theorem unrestrictedSpending_from_exact_ledger {n : ℕ} (h : ℝ)
    (A : PoissonCountCausalRule n) (p : UnboundedPoissonTape n)
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1))
    (L : List (CheapPhysicalOffer n)) (hL : L.Nodup)
    (hR : ∀ x∈L, x∈Set.range (rawPhysicalRepairAtom p))
    (hsel : ∀ i : Σ j : ℕ, Fin (p j).1, unrestrictedDecision h A p i.1 i.2=true ↔
      rawPhysicalRepairAtom p i ∈ L) :
    unrestrictedSpend h A p=(L.map (fun z => ENNReal.ofReal z.2.2)).sum ∧
      unrestrictedNumber h A p=(L.length:ℝ≥0∞) := by
  have hi : Injective (rawPhysicalRepairAtom p) := by
    intro i j H
    have H0 : (rawPhysicalRepairAtom p i).1=(rawPhysicalRepairAtom p j).1 := congrArg Prod.fst H
    exact hclock H0
  let B (i : Σ j : ℕ, Fin (p j).1) := unrestrictedDecision h A p i.1 i.2
  have H (c : CheapPhysicalOffer n→ℝ≥0∞) :
      (∑' j : ℕ, ∑ i : Fin (p j).1, if B ⟨j,i⟩ then c (rawPhysicalRepairAtom p ⟨j,i⟩) else 0) =
        (L.map c).sum := by
    calc
      _ = ∑' j : ℕ, ∑' i : Fin (p j).1, if B ⟨j,i⟩ then c (rawPhysicalRepairAtom p ⟨j,i⟩) else 0 :=
        tsum_congr fun j => by rw [tsum_fintype]
      _ = ∑' i : Σ j : ℕ, Fin (p j).1, if B i then c (rawPhysicalRepairAtom p i) else 0 :=
        (ENNReal.tsum_sigma' (fun i : Σ j : ℕ, Fin (p j).1 => if B i then c (rawPhysicalRepairAtom p i) else 0)).symm
      _ = _ := indexed_poisson_ledger_tsum _ hi L hL hR B hsel _
  exact ⟨H (fun z => ENNReal.ofReal z.2.2),(H (fun _ => 1)).trans (by simp)⟩

theorem components_empty_exact {n : ℕ} : components (⊥ : SimpleGraph (Fin n))=n := by
  let G : SimpleGraph (Fin n) := ⊥
  have hi : Injective G.connectedComponentMk := by
    intro i j h
    exact SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.eq.mp h)
  have hs : Surjective G.connectedComponentMk := by
    intro x
    induction x using Quot.ind with
    | mk i => exact ⟨i,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective G.connectedComponentMk ⟨hi,hs⟩).symm).trans (by simp)

theorem decodedCheapGraph_payment_count {n : ℕ} (K : ℕ) (hK : 1≤K)
    (h M : ℝ) (A : PoissonVirtualRule n) (s : PoissonRectangleSample (CheapPhysicalOffer n))
    (hgood : ∀ i : Fin s.1,s.2 i∈earlyCheapRegion n h M)
    (ht : StrictMono (Prod.fst ∘ s.2)) :
    components (decodedCheapGraph K h M A s) +
      (decodedEarlyPaidOccurs K h M A s).length = n := by
  let W := List.ofFn s.2
  let S := W.toFinset
  have hsorted : W.Pairwise (fun x y => x.1<y.1) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    simpa [W] using ht hij
  have hn : W.Nodup := List.nodup_ofFn_ofInjective (ht.injective.of_comp)
  have hsort : poissonChronologicalOffers S = W := by
    apply (List.toFinset_sort poissonChronoLe hn).mpr
    apply hsorted.imp
    intro z w hlt
    exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hlt)
  let step := poissonPhysicalReplayStep K A S
  let buy (z : CheapPhysicalOffer n) := decodedCheapBuy K h M A (z,s)
  have H (L P : List (CheapPhysicalOffer n)) (hW : W=P++L) :
      components (L.foldl step (P.foldl step (initialPartition n,⊥))).2 +
        (L.filter buy).length = components (P.foldl step (initialPartition n,⊥)).2 := by
    induction L generalizing P with
    | nil => simp
    | cons z zs ih =>
      let B := P.foldl step (initialPartition n,⊥)
      have hA : ∀ w∈P,w.1<z.1 := by
        have HH := (List.pairwise_append.mp (hW ▸ hsorted)).2.2
        exact fun w hw => HH _ hw _ List.mem_cons_self
      have hB : ∀ w∈zs,z.1≤w.1 := by
        have HH : (z::zs).Pairwise (fun x y : CheapPhysicalOffer n => x.1<y.1) :=
          (List.pairwise_append.mp (hW ▸ hsorted)).2.1
        exact fun w hw => ((List.pairwise_cons.mp HH).1 w hw).le
      have hBP : actualPoissonPhysicalReplay K A (S.filter (fun w => w.1<z.1))=B := by
        rw [actualPoissonPhysicalReplay_prefix,hsort,hW,strictHistory_filter_split P zs z hA hB]
      have hz : z∈earlyCheapRegion n h M := by
        have hzW : z∈W := hW.symm ▸ List.mem_append_right _ List.mem_cons_self
        obtain ⟨i,hi⟩ := List.mem_ofFn.mp hzW
        exact hi ▸ hgood i
      have hb := decodedCheapBuy_exact_physical K hK h M A s z hz
      change buy z=true ↔ poissonPhysicalBuy K A S
        (actualPoissonPhysicalReplay K A (S.filter (fun w => w.1<z.1))).1 z at hb
      rw [hBP] at hb
      have hW' : W=(P++[z])++zs := by simpa [List.append_assoc] using hW
      have Hrec := ih (P++[z]) hW'
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at Hrec
      change components (zs.foldl step (step B z)).2 + (zs.filter buy).length =
        components (step B z).2 at Hrec
      simp only [List.foldl_cons]
      by_cases hbuy : buy z=true
      · have hbuy' := hb.mp hbuy
        have hLabels : graphLabels B.2 B.1 := by
          rw [← hBP]
          exact (actualPoissonPhysicalReplay_sound K hK A _).2.1
        have he : ¬ B.2.Reachable z.2.1.val.1 z.2.1.val.2 := by
          intro h
          have hh := (hLabels _ _).mpr h
          exact hbuy'.2 (congrArg (fun j => j) (show poolPhysical K B.1 z.2.1.val.1 =
            poolPhysical K B.1 z.2.1.val.2 by unfold poolPhysical; rw [hh]))
        have hstep : (step B z).2 = completionMerge B.2 ⟨z.2.1,he⟩ := by
          simp [step,poissonPhysicalReplayStep,hbuy',completionMerge]
        have hcount := components_crossMerge_exact B.2 (⟨z.2.1,he⟩ : CrossEdge B.2)
        change components (completionMerge B.2 ⟨z.2.1,he⟩) + 1 = components B.2 at hcount
        rw [← hstep] at hcount
        simp only [List.filter_cons,hbuy,if_true,List.length_cons]
        change components (zs.foldl step (step B z)).2 + ((zs.filter buy).length+1) = components B.2
        omega
      · have hbuy' : ¬poissonPhysicalBuy K A S B.1 z := fun hh => hbuy (hb.mpr hh)
        have he : step B z=B := by simp [step,poissonPhysicalReplayStep,hbuy']
        simp only [List.filter_cons,hbuy,if_false]
        exact Hrec.trans (congrArg (fun b : VirtualPartition n × SimpleGraph (Fin n) => components b.2) he)
  have HH := H W [] (by simp)
  simp only [List.foldl_nil] at HH
  rw [decodedCheapGraph_eq_physicalReplay K hK h M A s hgood ht]
  unfold actualPoissonPhysicalReplay decodedEarlyPaidOccurs
  rw [hsort]
  exact HH.trans components_empty_exact

#print axioms decodedCheapGraph_payment_count
#print axioms unrestrictedSpending_from_exact_ledger
#print axioms indexed_poisson_ledger_tsum
#print axioms decodedEarlyPaidOccurs_cost_exact
#print axioms actual_combined_early_paid_iff
end AABFluid
