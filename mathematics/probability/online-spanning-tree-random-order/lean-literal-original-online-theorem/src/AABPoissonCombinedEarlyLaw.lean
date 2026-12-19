import AABPoissonCombinedEarlyForest
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1000000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def earlyCheapRectangle (n : ℕ) (h M : ℝ) : Set (CheapPhysicalOffer n) :=
  Set.Ioc 0 h ×ˢ (Set.univ ×ˢ Set.Ioc 0 (M/n))

theorem earlyCheapRectangle_m (n : ℕ) (h M : ℝ) : MeasurableSet (earlyCheapRectangle n h M) :=
  measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_Ioc)

theorem earlyCheapRectangle_intensity (n : ℕ) (h M : ℝ) :
    (fullPhysicalOfferIntensity n).restrict (earlyCheapRectangle n h M) =
      (poissonRawTime h).prod (poissonRawLabelPrice n M) := by
  unfold fullPhysicalOfferIntensity earlyCheapRectangle poissonRawTime poissonRawLabelPrice
  rw [← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_univ]

theorem earlyCheapRectangle_normalizes (n : ℕ) {h M : ℝ} (hh : 0≤h) (hM : 0≤M) :
    let μ := (fullPhysicalOfferIntensity n).restrict (earlyCheapRectangle n h M)
    μ Set.univ = ↑(cheapPoissonRate n h M) ∧ normPoissonMeasure μ = cheapPhysicalClockFirstLaw n h M := by
  dsimp only
  rw [earlyCheapRectangle_intensity]
  have H := cheapPoisson_clock_first n h M
  have H' := cheapPoisson_clock_first_probability n hh hM
  have M1 := congrArg (fun Q : Measure (CheapPhysicalOffer n) => Q Set.univ) H.map_eq
  dsimp only at M1
  rw [Measure.map_apply H.measurable MeasurableSet.univ,Set.preimage_univ,cheapPoissonIntensity_mass n hh hM] at M1
  refine ⟨M1.symm,?_⟩
  unfold cheapPhysicalClockFirstLaw
  rw [← H'.map_eq,cheapPoissonPointLaw,Measure.map_smul,H.map_eq,normPoissonMeasure,← M1]

theorem actual_combined_early_snapshot_law {n : ℕ} (hn : 2≤n)
    {h M : ℝ} (hh : 0<h) (hh1 : h<1) (hM : 0<M)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)) (hd : Measurable D) :
    (unboundedPoissonTapeLaw n hn).map
       (D ∘ earlyCheapHistoryCount h M code hc ∘ poissonStrictPastCounts h) =
      (poissonAuxLaw n h M).map (D ∘ tapeCountCode code) := by
  let P := unboundedPoissonTapeLaw n hn
  let Q := poissonAuxLaw n h M
  let N : ℕ := ⌈M/n⌉₊+1
  let W := earlyCheapRectangle n h M
  letI : IsProbabilityMeasure (unitPricePoissonStrip n) := unitPricePoissonStrip_probability hn
  letI : IsProbabilityMeasure P := unboundedPoissonTapeLaw_probability hn
  let C := earlyCheapHistoryCount h M code hc ∘ poissonStrictPastCounts h
  have hC : Measurable C :=
    (earlyCheapHistoryCount_measurable h M hc).comp (poissonStrictPastCounts_measurable h)
  have hB : W ⊆ physicalBoundedPrice n N := by
    intro z hz
    refine ⟨⟨hz.1.1,hz.1.2.trans hh1.le⟩,hz.2.1,hz.2.2.1,hz.2.2.2.trans ?_⟩
    exact (Nat.le_ceil (M/n)).trans (by exact_mod_cast (Nat.le_succ ⌈M/n⌉₊))
  obtain ⟨hκ,hν⟩ := earlyCheapRectangle_normalizes n hh.le hM.le
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hcE : (0:ℝ)<Fintype.card (CompleteEdge n) := by exact_mod_cast completeEdge_card_pos hn
  have hpos : (fullPhysicalOfferIntensity n).restrict W Set.univ ≠ 0 := by
    unfold W
    rw [hκ,cheapPoissonRate]
    exact_mod_cast (Real.toNNReal_pos.mpr (mul_pos (mul_pos hcE hh) (div_pos hM hnR))).ne'
  have hN : P.map C = Q.map (tapeCountCode code) := by
    apply measure_map_count_code_from_finite_queries P Q C (tapeCountCode code) hC
      (tapeCountCode_measurable hc)
    intro d u
    let U (j : Fin d) := finiteBoolQuerySet code (u j)
    have E := physical_window_unbounded_tape_count_law hn W (earlyCheapRectangle_m n h M) hB
      id measurable_id hpos d U (fun j => finiteBoolQuerySet_measurable hc (u j))
    dsimp only at E
    rw [Measure.map_id,hκ,hν,ENNReal.toNNReal_coe] at E
    refine (Measure.map_congr ?_).trans E.symm
    have HA (j : ℕ) : ∀ᵐ p ∂P, ∀ i : Fin (p j).1, ((p j).2 i).1 ≠ h :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => unitPricePoissonStrip n) j).quasiMeasurePreserving.ae
        (unitStripe_clock_avoids hn h)
    have HB : ∀ᵐ p ∂P, ∀ j, ∀ i : Fin (p j).1, ((p j).2 i).1 ≠ h := ae_all_iff.mpr HA
    filter_upwards [HB,unboundedPoissonTape_shifted_support hn] with p hneq hs
    funext j
    unfold C earlyCheapHistoryCount poissonStrictPastCounts
    simp only [Function.comp_apply]
    apply Finset.sum_congr rfl
    intro i _
    unfold poissonTapeCount
    congr 1
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_inter_iff,Set.mem_preimage]
    have ht : 0<((p i.val).2 k).1 := (hs i.val k).1.1
    have ht' := hneq i.val k
    simp only [earlyCheapRegion,W,earlyCheapRectangle,Set.mem_setOf_eq,Set.mem_prod,
      Set.mem_univ,true_and,Set.mem_Ioc,id_comp,Set.mem_Ioc, U] 
    simp only [shiftedPoissonOffer] 
    constructor
    · rintro ⟨⟨⟨h1,h2,h3⟩,h4⟩,h5⟩
      exact ⟨⟨⟨ht,h1.le⟩,h2,h3⟩,h4⟩
    · rintro ⟨⟨⟨h1,h2⟩,h3,h4⟩,h5⟩
      have h6 := lt_of_le_of_ne h2 ht'
      exact ⟨⟨⟨h6,h3,h4⟩,h5⟩,h6⟩

  rw [← Measure.map_map hd hC,← Measure.map_map hd (tapeCountCode_measurable hc),hN]
abbrev actualCheapPastIndex {n : ℕ} (h M t : ℝ) (p : UnboundedPoissonTape n) :=
  Σ j : Fin (⌈M/n⌉₊+1),
    {i : Fin (p j.val).1 // shiftedPoissonOffer j.val ((p j.val).2 i)∈earlyCheapRegion n h M ∧
      ((p j.val).2 i).1<t}

def actualCheapPastAtom {n : ℕ} {h M t : ℝ} {p : UnboundedPoissonTape n}
    (j : actualCheapPastIndex h M t p) : CheapPhysicalOffer n :=
  shiftedPoissonOffer j.1.val ((p j.1.val).2 j.2.val)

def actualCheapPastTape {n : ℕ} (h M t : ℝ) (p : UnboundedPoissonTape n) :
    PoissonRectangleSample (CheapPhysicalOffer n) :=
  ⟨Fintype.card (actualCheapPastIndex h M t p),
    actualCheapPastAtom ∘ (Fintype.equivFin (actualCheapPastIndex h M t p)).symm⟩

theorem actualCheapPastTape_count {n : ℕ} (h M t : ℝ) (p : UnboundedPoissonTape n)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code) :
    tapeCountCode code (actualCheapPastTape h M t p) =
      earlyCheapHistoryCount h M code hc (poissonStrictPastCounts t p) := by
  funext a
  unfold earlyCheapHistoryCount poissonStrictPastCounts
  let U := finiteBoolQuerySet code a
  let N : ℕ := ⌈M/n⌉₊+1
  let W (j : Fin N) : Set (CheapPhysicalOffer n) :=
    ((shiftedPoissonOffer j.val) ⁻¹' (earlyCheapRegion n h M ∩ U)) ∩ {z | z.1<t}
  let m := Fintype.card (actualCheapPastIndex h M t p)
  let E : Fin m ≃ actualCheapPastIndex h M t p := (Fintype.equivFin _).symm
  let H' : {i : actualCheapPastIndex h M t p // actualCheapPastAtom i ∈ U} ≃
      Σ j : Fin N, {i : Fin (p j.val).1 // (p j.val).2 i ∈ W j} :=
    ⟨fun q => ⟨q.val.1, ⟨q.val.2.val,⟨q.val.2.property.1,q.property⟩,q.val.2.property.2⟩⟩,
      fun q => ⟨⟨q.1,⟨q.2.val,q.2.property.1.1,q.2.property.2⟩⟩,q.2.property.1.2⟩,
      fun q => by cases q; rfl, fun q => by cases q; rfl⟩
  let H := (E.subtypeEquivOfSubtype (p:=fun i => actualCheapPastAtom i∈U)).trans H'
  change poissonTapeCount U ⟨m,actualCheapPastAtom ∘ E⟩ =
    ∑ j : Fin N,poissonTapeCount (W j) (p j.val)
  have left_card : poissonTapeCount U ⟨m,actualCheapPastAtom ∘ E⟩ =
      Fintype.card {i : Fin m // actualCheapPastAtom (E i) ∈ U} :=
    (Fintype.card_of_subtype (Finset.univ.filter _) (fun i => Finset.mem_filter_univ i)).symm
  rw [left_card,Fintype.card_congr H,Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  unfold poissonTapeCount
  apply Fintype.card_of_subtype
  intro i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]

theorem actualCheapPastAtom_distinct {n : ℕ} {h M t : ℝ} {p : UnboundedPoissonTape n}
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1)) :
    Injective (Prod.fst ∘ (@actualCheapPastAtom n h M t p)) := by
  rintro ⟨j,i⟩ ⟨k,l⟩ H
  have E := hclock (a₁:=⟨j.val,i.val⟩) (a₂:=⟨k.val,l.val⟩) H
  have e : j=k := Fin.ext (congrArg Sigma.fst E)
  subst k
  have F : i.val=l.val := eq_of_heq (Sigma.mk.inj E).2
  exact congrArg (Sigma.mk j) (Subtype.ext F)

theorem actual_combined_early_snapshot_eventwise {n : ℕ} (h M t : ℝ) (p : UnboundedPoissonTape n)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n))
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s)
    (hclock : Injective (fun i : Σ j : ℕ, Fin (p j).1 => ((p i.1).2 i.2).1)) :
    let s := actualCheapPastTape h M t p
    D (earlyCheapHistoryCount h M code hc (poissonStrictPastCounts t p)) =
      ⟨s.1,s.2 ∘ Tuple.sort (Prod.fst ∘ s.2)⟩ := by
  rw [← actualCheapPastTape_count h M t p hc]
  exact decoded_count_code_matches_sorted_tape hD _
    ((actualCheapPastAtom_distinct hclock).comp (Fintype.equivFin _).symm.injective)

#print axioms actual_combined_early_snapshot_eventwise
#print axioms actual_combined_early_snapshot_law
end AABFluid
