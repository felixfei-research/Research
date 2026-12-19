import AABPoissonPhysicalRepairHistory
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 850000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def repairStrictPastRegion {n : ℕ} (η t : ℝ) (j : ℕ) :
    Set (CheapPhysicalOffer n) :=
  {z | shiftedPoissonOffer j z ∈ physicalRepairAcceptWindow n η ∧ z.1<t}

abbrev repairStrictPastIndex {n : ℕ} (η t : ℝ) (p : UnboundedPoissonTape n) :=
  Σ j : Fin (repairPastCap n t),
    {i : Fin (p j.val).1 // (p j.val).2 i ∈ repairStrictPastRegion η t j.val}

def repairStrictPastAtom {n : ℕ} {η t : ℝ} {p : UnboundedPoissonTape n}
    (i : repairStrictPastIndex η t p) : CheapPhysicalOffer n :=
  repairPhysicalToLog n η (shiftedPoissonOffer i.1.val ((p i.1.val).2 i.2.val))

def actualRepairStrictPastTape {n : ℕ} (η t : ℝ) (p : UnboundedPoissonTape n) :
    PoissonRectangleSample (CheapPhysicalOffer n) :=
  ⟨Fintype.card (repairStrictPastIndex η t p),
    repairStrictPastAtom ∘ (Fintype.equivFin (repairStrictPastIndex η t p)).symm⟩

theorem physicalRepairStrictPastTape_count {n : ℕ} (η t : ℝ) (p : UnboundedPoissonTape n)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code) :
    tapeCountCode code (actualRepairStrictPastTape η t p) =
      physicalRepairCausalCounts η code hc t (poissonStrictPastCounts t p) := by
  funext a
  rw [physicalRepairCausalCounts_exact]
  let U := finiteBoolQuerySet code a
  let N := repairPastCap n t
  let R (j : Fin N) := repairStrictPastRegion (n:=n) η t j.val
  let W (j : Fin N) : Set (CheapPhysicalOffer n) :=
    R j ∩ ((repairPhysicalToLog n η ∘ shiftedPoissonOffer j.val) ⁻¹' U)
  have hi (j : Fin N) : W j =
      ((shiftedPoissonOffer j.val ⁻¹' physicalRepairAcceptWindow n η) ∩
         ((repairPhysicalToLog n η ∘ shiftedPoissonOffer j.val) ⁻¹' U)) ∩
          {z | z.1<t} := by
    ext z
    simp only [W,R,repairStrictPastRegion,Set.mem_inter_iff,Set.mem_preimage,Set.mem_setOf_eq]
    tauto
  let m := Fintype.card (repairStrictPastIndex η t p)
  let E : Fin m ≃ repairStrictPastIndex η t p := (Fintype.equivFin _).symm
  let H' : {i : repairStrictPastIndex η t p // repairStrictPastAtom i ∈ U} ≃
      Σ j : Fin N, {i : Fin (p j.val).1 // (p j.val).2 i ∈ W j} :=
    ⟨fun q => ⟨q.val.1, ⟨q.val.2.val,q.val.2.property,q.property⟩⟩,
      fun q => ⟨⟨q.1,⟨q.2.val,q.2.property.1⟩⟩,q.2.property.2⟩,
      fun q => by cases q; rfl, fun q => by cases q; rfl⟩
  let H := (E.subtypeEquivOfSubtype (p:=fun i => repairStrictPastAtom i∈U)).trans H'
  change poissonTapeCount U ⟨m,repairStrictPastAtom ∘ E⟩ = _
  have left_card : poissonTapeCount U ⟨m,repairStrictPastAtom ∘ E⟩ =
      Fintype.card {i : Fin m // repairStrictPastAtom (E i) ∈ U} :=
    (Fintype.card_of_subtype (Finset.univ.filter _) (fun i => Finset.mem_filter_univ i)).symm
  rw [left_card,Fintype.card_congr H,Fintype.card_sigma,Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hi]
  unfold poissonTapeCount
  apply Fintype.card_of_subtype
  intro i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

theorem physicalRepairStrictPastTape_decoded {n : ℕ} (η t : ℝ) (p : UnboundedPoissonTape n)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n))
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s)
    (hclock : Function.Injective (Prod.fst ∘ (@repairStrictPastAtom n η t p))) :
    let s := actualRepairStrictPastTape η t p
    D (physicalRepairCausalCounts η code hc t (poissonStrictPastCounts t p)) =
      ⟨s.1,s.2 ∘ Tuple.sort (Prod.fst ∘ s.2)⟩ := by
  rw [← physicalRepairStrictPastTape_count η t p hc]
  exact decoded_count_code_matches_sorted_tape hD _ (hclock.comp (Fintype.equivFin _).symm.injective)

local instance {n : ℕ} : MeasurableSpace (SimpleGraph (Fin n)) := ⊤

theorem physicalCausalRepairRule_eventwise {n : ℕ} (η : ℝ) (p : UnboundedPoissonTape n)
    (z : CheapPhysicalOffer n) {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)) (hm : Measurable D)
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s)
    (G : (PoissonHistoryQuery n→ℕ) → SimpleGraph (Fin n)) (hG : Measurable G)
    (hties : Function.Injective (Prod.fst ∘ (@repairStrictPastAtom n η z.1 p))) :
    let s := actualRepairStrictPastTape η z.1 p
    let L := List.ofFn (s.2 ∘ Tuple.sort (Prod.fst ∘ s.2))
    (physicalCausalRepairRule η code hc D hm G hG).accepts z p = true ↔
      z∈physicalRepairAcceptWindow n η ∧
        repairOfferEligible ((repairChronoReplay (repairNormalizedPrice n)
          (G (poissonStrictPastCounts z.1 p)) L).1) z := by
  dsimp only [PoissonCountCausalRule.accepts,physicalCausalRepairRule]
  rw [decide_eq_true_eq,physicalRepairStrictPastTape_decoded η z.1 p hc D hD hties]
  unfold repairDecodedGraph
  rw [← repairLabelReplay_exact]
  simp [List.map_ofFn,Function.comp_def]

#print axioms physicalCausalRepairRule_eventwise
#print axioms physicalRepairStrictPastTape_count
#print axioms physicalRepairStrictPastTape_decoded
end AABFluid
