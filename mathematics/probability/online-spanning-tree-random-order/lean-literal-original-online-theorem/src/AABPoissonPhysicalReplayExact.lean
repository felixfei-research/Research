import AABPoissonCombinedReplayLaw
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1100000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

theorem repairPhysicalToLog_clock_strict {n : ℕ} {η : ℝ} (hη : 0<η)
    {x y : CheapPhysicalOffer n} (hxy : x.1<y.1) (hy : y.1<1) :
    (repairPhysicalToLog n η x).1 < (repairPhysicalToLog n η y).1 := by
  change Real.log (η/(1-x.1)) < Real.log (η/(1-y.1))
  have hx := hxy.trans hy
  apply Real.log_lt_log (div_pos hη (sub_pos.mpr hx))
  exact div_lt_div_of_pos_left hη (sub_pos.mpr hy) (by linarith only [hxy])

theorem actualRepairStrictPastTape_exact_chronological {n : ℕ} (hn : 0<n) {η t : ℝ}
    (hη : 0<η) (ht : t<1) (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1),0≤((p j).2 i).2.2)
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1)) :
    let s := actualRepairStrictPastTape η t p
    List.ofFn (s.2 ∘ Tuple.sort (Prod.fst ∘ s.2)) =
      (poissonChronologicalOffers (physicalRepairPastSet hn (η:=η) ht p hp)).map
        (repairPhysicalToLog n η) := by
  let s := actualRepairStrictPastTape η t p
  let L := poissonChronologicalOffers (physicalRepairPastSet hn (η:=η) ht p hp)
  let T := List.ofFn (s.2 ∘ Tuple.sort (Prod.fst ∘ s.2))
  let f := repairPhysicalToLog n η
  have hclock' : Injective (Prod.fst ∘ s.2) :=
    (repairStrictPastAtom_log_distinct_of_global hη hclock t).comp (Fintype.equivFin _).symm.injective
  have hMono : StrictMono (Prod.fst ∘ (s.2 ∘ Tuple.sort (Prod.fst ∘ s.2))) :=
    (Tuple.monotone_sort (Prod.fst ∘ s.2)).strictMono_of_injective
      (hclock'.comp (Tuple.sort (Prod.fst ∘ s.2)).injective)
  have htS : T.Pairwise (fun x y => x.1<y.1) := by
    rw [List.pairwise_iff_get]
    intro i j hij
    simpa [T] using hMono hij
  have Lmem (z : CheapPhysicalOffer n) :
      z∈L ↔ z∈physicalRepairAcceptWindow n η ∧ z.1<t ∧ z∈Set.range (rawPhysicalRepairAtom p) :=
    (Finset.mem_sort _).trans (physicalRepairPastSet_mem hn ht p hp z)
  have hLs : L.Pairwise (fun x y => x.1<y.1) := by
    have HS : L.Pairwise poissonChronoLe := Finset.sort_sorted _ _
    have HN : L.Nodup := Finset.sort_nodup _ _
    rw [List.pairwise_iff_get] at HS ⊢
    intro i j hij
    have hle := poisson_chrono_le_clock (HS i j hij)
    refine lt_of_le_of_ne hle ?_
    intro he
    have hi := (Lmem _).mp (List.get_mem L i)
    have hj := (Lmem _).mp (List.get_mem L j)
    obtain ⟨a,ha⟩ := hi.2.2
    obtain ⟨b,hb⟩ := hj.2.2
    have hab : a=b := hclock (by rw [← ha,← hb] at he; exact he)
    have het : L.get i = L.get j := ha.symm.trans ((congrArg (rawPhysicalRepairAtom p) hab).trans hb)
    exact (ne_of_lt hij) ((List.nodup_iff_injective_get.mp HN) het)
  have hLm : (L.map f).Pairwise (fun x y => x.1<y.1) := by
    rw [List.pairwise_map]
    have Hmem : ∀ z ∈ L,z.1<1 := fun z hz => (Lmem z |>.mp hz).2.1.trans ht
    rw [List.pairwise_iff_get] at hLs ⊢
    intro i j hij
    exact repairPhysicalToLog_clock_strict hη (hLs i j hij) (Hmem _ (List.get_mem L j))
  have hTfin : T.toFinset=(L.map f).toFinset := by
    ext x
    simp only [List.mem_toFinset,List.mem_map,T,List.mem_ofFn,Function.comp_apply]
    constructor
    · rintro ⟨i,rfl⟩
      let E := (Fintype.equivFin (repairStrictPastIndex η t p)).symm
      let j := E (Tuple.sort (Prod.fst ∘ s.2) i)
      let z := rawPhysicalRepairAtom p ⟨j.1.val,j.2.val⟩
      exact ⟨z,(Lmem z).mpr ⟨j.2.property.1,j.2.property.2,_,rfl⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨hw,hq,i,rfl⟩ := (Lmem z).mp hz
      have hb := physicalRepair_pastStripe_lt_cap hn ht (z:=(p i.1).2 i.2) hq (hp i.1 i.2) hw
      let j : repairStrictPastIndex η t p := ⟨⟨i.1,hb⟩,⟨i.2,hw,hq⟩⟩
      let E := Fintype.equivFin (repairStrictPastIndex η t p)
      let a := (Tuple.sort (Prod.fst ∘ s.2)).symm (E j)
      refine ⟨a,?_⟩
      change repairStrictPastAtom (E.symm (Tuple.sort (Prod.fst ∘ s.2) a)) = _
      rw [show Tuple.sort (Prod.fst ∘ s.2) a = E j from Equiv.apply_symm_apply _ _,
        E.symm_apply_apply]
      rfl
  have HT : T.Nodup := htS.imp (fun h => fun e => (ne_of_lt h) (congrArg Prod.fst e))
  have HL : (L.map f).Nodup := hLm.imp (fun h => fun e => (ne_of_lt h) (congrArg Prod.fst e))
  have hCo {x y : CheapPhysicalOffer n} (h : x.1<y.1) : poissonChronoLe x y :=
    Prod.Lex.toLex_le_toLex.mpr (Or.inl h)
  have ST : T.Sorted poissonChronoLe := htS.imp hCo
  have SL : (L.map f).Sorted poissonChronoLe := hLm.imp hCo
  change T=L.map f
  rw [← (List.toFinset_sort poissonChronoLe HT).mpr ST,hTfin,
    (List.toFinset_sort poissonChronoLe HL).mpr SL]

theorem physical_native_outcome_eq_actual_replay {n : ℕ} (hn : 0<n) {η t : ℝ}
    (hη : 0<η) (ht : t<1) (p : UnboundedPoissonTape n)
    (hp : ∀ j (i : Fin (p j).1),0≤((p j).2 i).2.2)
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1))
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n))
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s)
    (G : SimpleGraph (Fin n)) :
    normalizedHorizonOutcome η (G,D (physicalRepairCausalCounts η code hc t
      (poissonStrictPastCounts t p))) =
      repairChronoReplay (fun z => z.2.2) G
        (poissonChronologicalOffers (physicalRepairPastSet hn (η:=η) ht p hp)) := by
  rw [physicalRepairStrictPastTape_decoded η t p hc D hD
    (repairStrictPastAtom_log_distinct_of_global hη hclock t)]
  unfold normalizedHorizonOutcome
  dsimp only
  rw [actualRepairStrictPastTape_exact_chronological hn hη ht p hp hclock]
  let L := poissonChronologicalOffers (physicalRepairPastSet hn (η:=η) ht p hp)
  have HL (z) (hz : z∈L) : z.1<1 :=
    ((physicalRepairPastSet_mem hn ht p hp z).mp ((Finset.mem_sort _).mp hz)).2.1.trans ht
  have H := repairChronoReplay_log_exact hn hη G L HL
  exact Prod.ext H.1.symm H.2.symm

theorem rawHorizon_clock_strictMono {Y : Type*} {T : ℝ} (hT : 0≤T)
    (p : (ℕ→ℝ) × (ℕ→Y)) {m : ℕ} (hm : p.1∈rawHorizonSlice T m) :
    StrictMono (Prod.fst ∘ (rawHorizonReadout T p).2) := by
  have hpos := ((rawHorizonSlice_iff hT _ _).mp hm).2.2
  let k := rawHorizonSize T p.1
  have hk : k=m := rawHorizonSize_of_mem hT hm
  change StrictMono (arrivalCumulative (arrivalPrefix k p.1))
  intro i j hij
  have H (u : Fin k) : arrivalCumulative (arrivalPrefix k p.1) u =
      cumulativeRawPrefix p.1 (u.val+1) := by
    unfold arrivalCumulative arrivalPrefix cumulativeRawPrefix
    simp only [Fin.le_iff_val_le_val]
    rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ u.val then p.1 k else 0)]
    symm
    calc
      _ = ∑ k ∈ Finset.range (u.val+1), (if k ≤ u.val then p.1 k else 0) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      _ = _ := Finset.sum_subset (Finset.range_mono u.isLt) (fun k _ hn => by
        have hkn : ¬k≤u.val := by simpa [Finset.mem_range,Nat.lt_succ_iff] using hn
        simp [hkn])
  rw [H i,H j]
  have hj : j.val+1=(i.val+1)+(j.val-i.val) := by omega
  have HS : cumulativeRawPrefix p.1 (j.val+1) = cumulativeRawPrefix p.1 (i.val+1) +
      ∑ u ∈ Finset.range (j.val-i.val),p.1 (i.val+1+u) := by
    nth_rw 1 [hj]
    unfold cumulativeRawPrefix
    rw [Finset.sum_range_add]
  rw [HS]
  have HQ : 0 < ∑ u ∈ Finset.range (j.val-i.val),p.1 (i.val+1+u) := by
    apply Finset.sum_pos
    · intro u hu
      apply hpos
      have := Finset.mem_range.mp hu
      omega
    · exact Finset.nonempty_range_iff.mpr (by omega)
  linarith only [HQ]

theorem canonical_horizon_decoder_exact {n : ℕ} {T : ℝ} (hT : 0≤T)
    (p : (ℕ→ℝ) × (ℕ→CompleteEdge n × ℝ)) {m : ℕ} (hm : p.1∈rawHorizonSlice T m)
    {code : CheapPhysicalOffer n→ℕ→Bool}
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n))
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s) :
    D (tapeCountCode code (rawHorizonReadout T p))=rawHorizonReadout T p :=
  hD _ (rawHorizon_clock_strictMono hT p hm)

#print axioms canonical_horizon_decoder_exact
#print axioms physical_native_outcome_eq_actual_replay
#print axioms actualRepairStrictPastTape_exact_chronological
end AABFluid
