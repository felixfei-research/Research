import AABPoissonLowerCheapLaw
import AABPoissonCombinedAccounting
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1100000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

theorem actual_unrestricted_finite_selected_ledger {n : ℕ} (h : ℝ)
    (A : PoissonCountCausalRule n) (p : UnboundedPoissonTape n)
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1))
    (hN : unrestrictedNumber h A p ≠ ∞) :
    ∃ L : List (CheapPhysicalOffer n), L.Nodup ∧ L.Pairwise poissonChronoLe ∧
      (∀ x∈L, x∈Set.range (rawPhysicalRepairAtom p)) ∧
      (∀ i : Σ j : ℕ, Fin (p j).1, unrestrictedDecision h A p i.1 i.2=true ↔
        rawPhysicalRepairAtom p i ∈ L) := by
  let I := Σ j : ℕ, Fin (p j).1
  let B (i : I) := unrestrictedDecision h A p i.1 i.2
  let c (i : I) : ℝ≥0∞ := if B i then 1 else 0
  have E : ∑' i,c i = unrestrictedNumber h A p := by
    rw [ENNReal.tsum_sigma']
    unfold unrestrictedNumber
    simp_rw [tsum_fintype]
    rfl
  have hf0 := ENNReal.finite_const_le_of_tsum_ne_top (a:=c) (E ▸ hN) (by norm_num : (1:ℝ≥0∞)≠0)
  have hset : Set.Finite {i : I | B i = true} := by
    convert hf0 using 1
    ext i
    cases hi : B i <;> simp [c,hi]
  let S := hset.toFinset.image (rawPhysicalRepairAtom p)
  let L := poissonChronologicalOffers S
  have hmem (x : CheapPhysicalOffer n) : x∈L ↔ ∃ i : I, B i=true ∧ rawPhysicalRepairAtom p i=x := by
    simp only [L,poissonChronologicalOffers,S,Finset.mem_sort,Finset.mem_image,Set.Finite.mem_toFinset]
    rfl
  have hinj : Injective (rawPhysicalRepairAtom p) :=
    fun _ _ h => hclock (show (rawPhysicalRepairAtom p _).1 = (rawPhysicalRepairAtom p _).1 from congrArg (Prod.fst : CheapPhysicalOffer n → ℝ) h)
  refine ⟨L,Finset.sort_nodup _ _,Finset.sort_sorted _ _,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := (hmem x).mp hx
    exact ⟨i,rfl⟩
  · intro i
    rw [hmem]
    exact ⟨fun h => ⟨i,h,rfl⟩,fun ⟨j,h,e⟩ => hinj e ▸ h⟩

theorem lowerCheapVirtualReplay_filter {n : ℕ} (K : ℕ) (D : PoissonVirtualRule n)
    (S : Finset (CheapPhysicalOffer n)) (keep : CheapPhysicalOffer n → Bool)
    (hD : ∀ z∈S, ∀ b, D z (S.filter (fun w => w.1<z.1)) b = keep z) :
    actualPoissonVirtualReplay K D S =
      (((poissonChronologicalOffers S).filter keep).map (fun z => z.2.1)).foldl
        (followSelectedVirtual K) (initialPartition n) := by
  have H (L : List (CheapPhysicalOffer n)) (b : VirtualPartition n) (hL : ∀ z∈L,z∈S) :
      L.foldl (poissonVirtualStep K D S) b =
        ((L.filter keep).map (fun z => z.2.1)).foldl (followSelectedVirtual K) b := by
    induction L generalizing b with
    | nil => rfl
    | cons z L ih =>
      have hz := hD z (hL z (by simp)) b
      have ht := fun y hy => hL y (List.mem_cons_of_mem _ hy)
      cases hk : keep z <;> simp [poissonVirtualStep,hz,hk,followSelectedVirtual] <;> exact ih _ ht
  exact H _ _ (fun z hz => by simpa [poissonChronologicalOffers] using hz)

theorem actual_lowerVirtualReplay_deletion_ledger {n : ℕ}
    (K : ℕ) (A : PoissonCountCausalRule n) (h M : ℝ) (p : UnboundedPoissonTape n)
    (hs : ∀ j (i : Fin (p j).1), ((p j).2 i).2.2 ∈ Set.Ioc (0:ℝ) 1)
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1))
    (L : List (CheapPhysicalOffer n)) (hL : L.Nodup) (horder : L.Pairwise poissonChronoLe)
    (hR : ∀ x∈L, x∈Set.range (rawPhysicalRepairAtom p))
    (hsel : ∀ i : Σ j : ℕ, Fin (p j).1, unrestrictedDecision h A p i.1 i.2=true ↔
      rawPhysicalRepairAtom p i ∈ L) :
    let T := actualCheapPastTape h M h p
    let D := lowerSeededVirtualRule A (poissonPriceSplitCounts (M/n) 1 p)
    actualPoissonVirtualReplay K D (strictMarkedHistory Prod.fst T.2 h) =
      (((L.filter fun z => decide (z.2.2≤M/n)).map fun z => z.2.1)).foldl
        (followSelectedVirtual K) (initialPartition n) := by
  dsimp only
  let T := actualCheapPastTape h M h p
  let D := lowerSeededVirtualRule A (poissonPriceSplitCounts (M/n) 1 p)
  let S := strictMarkedHistory Prod.fst T.2 h
  have hp (j : ℕ) (i : Fin (p j).1) : (j:ℝ)<(shiftedPoissonOffer j ((p j).2 i)).2.2 := by
    change (j:ℝ)<(j:ℝ)+((p j).2 i).2.2
    linarith [(hs j i).1]
  have hd : Injective T.2 := by
    have he := actualCheapPastAtom_distinct (h:=h) (M:=M) (t:=h) hclock
    exact fun i j E => (Fintype.equivFin _).symm.injective (he (congrArg (Prod.fst : CheapPhysicalOffer n → ℝ) E))
  have hS (z : CheapPhysicalOffer n) :
      z∈S ↔ z∈earlyCheapRegion n h M ∧ z.1<h ∧ z∈Set.range (rawPhysicalRepairAtom p) := by
    have e : z∈S ↔ z∈List.ofFn T.2 ∧ z.1<h := by
      simp only [S,strictMarkedHistory,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_ofFn]
      constructor
      · rintro ⟨i,ht,rfl⟩; exact ⟨⟨i,rfl⟩,ht⟩
      · rintro ⟨⟨i,rfl⟩,ht⟩; exact ⟨i,ht,rfl⟩
    rw [e,actualCheapPastTape_members h M h p hp]
    tauto
  have hD (z : CheapPhysicalOffer n) (hz : z∈S) (b : VirtualPartition n) :
      D z (S.filter (fun w => w.1<z.1)) b = A.accepts z p := by
    have ht := (hS z).mp hz |>.2.1
    have E : S.filter (fun w => w.1<z.1) = strictMarkedHistory Prod.fst T.2 z.1 := by
      ext w
      simp only [S,strictMarkedHistory,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨⟨i,_,rfl⟩,hw⟩; exact ⟨i,hw,rfl⟩
      · rintro ⟨i,hw,rfl⟩; exact ⟨⟨i,hw.trans ht,rfl⟩,hw⟩
    rw [E]
    exact lowerSeededVirtualRule_actualCheapPastTape A h M p z ht.le hs hd b
  have E := lowerCheapVirtualReplay_filter K D S (fun z => A.accepts z p) hD
  change actualPoissonVirtualReplay K D S = _
  rw [E]
  have eL : (poissonChronologicalOffers S).filter (fun z => A.accepts z p) =
      L.filter (fun z => decide (z.2.2≤M/n)) := by
    apply List.eq_of_perm_of_sorted (r:=poissonChronoLe)
    · apply (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _) (hL.filter _)).2
      intro z
      simp only [List.mem_filter,poissonChronologicalOffers,Finset.mem_sort,decide_eq_true_eq]
      constructor
      · rintro ⟨hz,ha⟩
        obtain ⟨hr,ht,i,rfl⟩ := (hS z).mp hz
        exact ⟨(hsel i).mp (by simp [unrestrictedDecision,rawPhysicalRepairAtom] at ha ht ⊢; exact ⟨ht,ha⟩),hr.2.2⟩
      · rintro ⟨hz,hcap⟩
        obtain ⟨i,rfl⟩ := hR z hz
        have ha := (hsel i).mpr hz
        have H : (rawPhysicalRepairAtom p i).1<h ∧ A.accepts (rawPhysicalRepairAtom p i) p=true := by
          simpa [unrestrictedDecision,rawPhysicalRepairAtom] using ha
        have Hpos : 0 < (rawPhysicalRepairAtom p i).2.2 := (Nat.cast_nonneg _).trans_lt (hp i.1 i.2)
        exact ⟨(hS _).mpr ⟨⟨H.1,Hpos,hcap⟩,H.1,⟨i,rfl⟩⟩,H.2⟩
    · exact (Finset.sort_sorted _ _).filter _
    · exact horder.filter _
  rw [eL]

private theorem selectedPrice_toFinset {n : ℕ} (L : List (CheapPhysicalOffer n)) (hL : L.Nodup) :
    poissonSelectedPrice L = ∑ z ∈ L.toFinset, z.2.2 := by
  induction L with
  | nil => simp [poissonSelectedPrice]
  | cons z L ih =>
    rw [List.nodup_cons] at hL
    rw [List.toFinset_cons,Finset.sum_insert (by simpa using hL.1)]
    simp only [poissonSelectedPrice,List.map_cons,List.sum_cons]
    rw [← ih hL.2]
    rfl

theorem actual_lowerPaid_le_selected_cheap_price {n : ℕ}
    (K : ℕ) (A : PoissonCountCausalRule n) (h M : ℝ) (p : UnboundedPoissonTape n)
    (hs : ∀ j (i : Fin (p j).1), ((p j).2 i).2.2 ∈ Set.Ioc (0:ℝ) 1)
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1))
    (L : List (CheapPhysicalOffer n)) (hL : L.Nodup)
    (hR : ∀ x∈L, x∈Set.range (rawPhysicalRepairAtom p))
    (hsel : ∀ i : Σ j : ℕ, Fin (p j).1, unrestrictedDecision h A p i.1 i.2=true ↔
      rawPhysicalRepairAtom p i ∈ L) :
    poissonPaid K M (lowerSeededVirtualRule A (poissonPriceSplitCounts (M/n) 1 p))
      (actualCheapPastTape h M h p) ≤
      poissonSelectedPrice (L.filter fun z => decide (z.2.2≤M/n)) := by
  let T := actualCheapPastTape h M h p
  let D := lowerSeededVirtualRule A (poissonPriceSplitCounts (M/n) 1 p)
  let W := L.filter fun z => decide (z.2.2≤M/n)
  have hp (j : ℕ) (i : Fin (p j).1) : (j:ℝ)<(shiftedPoissonOffer j ((p j).2 i)).2.2 := by
    change (j:ℝ)<(j:ℝ)+((p j).2 i).2.2
    linarith [(hs j i).1]
  have hd : Injective T.2 := by
    have he := actualCheapPastAtom_distinct (h:=h) (M:=M) (t:=h) hclock
    exact fun i j E => (Fintype.equivFin _).symm.injective (he (congrArg (Prod.fst : CheapPhysicalOffer n → ℝ) E))
  let I : Finset (Fin T.1) := Finset.univ.filter (fun i => T.2 i ∈ W)
  have htape (i : Fin T.1) : T.2 i ∈ earlyCheapRegion n h M ∧ (T.2 i).1<h ∧
      T.2 i ∈ Set.range (rawPhysicalRepairAtom p) :=
    (actualCheapPastTape_members h M h p hp).mp (List.mem_ofFn.mpr ⟨i,rfl⟩)
  calc
    _ ≤ ∑ i : Fin T.1, if T.2 i∈W then (T.2 i).2.2 else 0 := by
      apply Finset.sum_le_sum
      intro i _
      unfold poissonPriceScore
      dsimp only
      split
      · rename_i hc
        have ht := htape i
        have hA : A.accepts (T.2 i) p=true :=
          (lowerSeededVirtualRule_actualCheapPastTape A h M p (T.2 i) ht.2.1.le hs hd _).symm.trans hc.2.2
        obtain ⟨j,hj⟩ := ht.2.2
        have hb : unrestrictedDecision h A p j.1 j.2=true := by
          change (decide ((rawPhysicalRepairAtom p j).1<h) && A.accepts (rawPhysicalRepairAtom p j) p)=true
          rw [hj]
          simp [ht.2.1,hA]
        have hmem : T.2 i∈W := List.mem_filter.mpr ⟨hj ▸ (hsel j).mp hb, by simpa using hc.1.2⟩
        rw [if_pos hmem]
      · split
        · exact (htape i).1.2.1.le
        · exact le_rfl
    _ = ∑ i∈I, (T.2 i).2.2 := (Finset.sum_filter _ _).symm
    _ = ∑ z ∈ I.image T.2, z.2.2 := (Finset.sum_image (s:=I) (f:=fun z : CheapPhysicalOffer n => z.2.2) (fun a _ b _ e => hd e)).symm
    _ ≤ ∑ z ∈ W.toFinset, z.2.2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro z hz
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
        exact List.mem_toFinset.mpr ((Finset.mem_filter.mp hi).2)
      · intro z hz _
        obtain ⟨j,rfl⟩ := hR z (List.mem_filter.mp (List.mem_toFinset.mp hz)).1
        exact (Nat.cast_nonneg _).trans (hp j.1 j.2).le
    _ = _ := (selectedPrice_toFinset W (hL.filter _)).symm

private theorem ofReal_selectedPrice {n : ℕ} (L : List (CheapPhysicalOffer n))
    (h : ∀ z∈L, 0≤z.2.2) :
    ENNReal.ofReal (poissonSelectedPrice L) = (L.map (fun z => ENNReal.ofReal z.2.2)).sum := by
  induction L with
  | nil => simp [poissonSelectedPrice]
  | cons z L ih =>
    have hL : ∀ x∈L, 0≤x.2.2 := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have H : 0 ≤ poissonSelectedPrice L := List.sum_nonneg (fun y hy => by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact hL x hx)
    change ENNReal.ofReal (z.2.2+poissonSelectedPrice L) =
      ENNReal.ofReal z.2.2 + (L.map (fun x => ENNReal.ofReal x.2.2)).sum
    rw [ENNReal.ofReal_add (h z (by simp)) H, ih hL]

theorem actual_aux_lower_pathwise_against_unrestricted {n K : ℕ} (hn : 2≤n) (hK : 1≤K)
    (A : PoissonCountCausalRule n) {h M B : ℝ} (hM : 0<M) (hB : 0≤B)
    (p : UnboundedPoissonTape n)
    (hs : ∀ j (i : Fin (p j).1), ((p j).2 i).2.2 ∈ Set.Ioc (0:ℝ) 1)
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1))
    (htree : (unrestrictedGraph h A p).IsTree)
    (hN : unrestrictedNumber h A p ≠ ∞) :
    ENNReal.ofReal (genuinePoissonAuxCost K h M B
      (lowerSeededVirtualRule A (poissonPriceSplitCounts (M/n) 1 p)) (actualCheapPastTape h M h p)) ≤
    ENNReal.ofReal (1+B/M) * unrestrictedSpend h A p := by
  obtain ⟨L,hL,ho,hR,hsel⟩ := actual_unrestricted_finite_selected_ledger h A p hclock hN
  have hLpos (z : CheapPhysicalOffer n) (hz : z∈L) : 0≤z.2.2 := by
    obtain ⟨i,rfl⟩ := hR z hz
    exact add_nonneg (Nat.cast_nonneg _) (hs i.1 i.2).1.le
  have hG := unrestricted_selected_graph_from_exact_ledger h A p L hR hsel
  have hGC : (selectedGraph n (L.map fun z => z.2.1)).Connected := hG ▸ htree.isConnected
  have hcost := poisson_physical_lower_deletion_objective (K:=K) (by omega : 0<n) hK hB hM L hLpos hGC
  have hterm := actual_lowerVirtualReplay_deletion_ledger K A h M p hs hclock L hL ho hR hsel
  have hpay := actual_lowerPaid_le_selected_cheap_price K A h M p hs hclock L hL hR hsel
  have hspend := (unrestrictedSpending_from_exact_ledger h A p hclock L hL hR hsel).1
  rw [← ofReal_selectedPrice L hLpos] at hspend
  rw [hspend,← ENNReal.ofReal_mul (by positivity : 0≤1+B/M)]
  apply ENNReal.ofReal_le_ofReal
  unfold genuinePoissonAuxCost
  rw [hterm]
  exact (add_le_add_right hpay _).trans hcost

#print axioms actual_aux_lower_pathwise_against_unrestricted
#print axioms actual_lowerPaid_le_selected_cheap_price
#print axioms actual_lowerVirtualReplay_deletion_ledger
#print axioms actual_unrestricted_finite_selected_ledger
end AABFluid
