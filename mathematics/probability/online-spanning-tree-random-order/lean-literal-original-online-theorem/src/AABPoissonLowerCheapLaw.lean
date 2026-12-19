import AABPoissonCombinedEarlyLaw
import AABPoissonPriceSplit
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1000000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSpace (Option (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

abbrev PhysicalCountQuery (n : ℕ) := {U : Set (CheapPhysicalOffer n) // MeasurableSet U}

def lowerCheapCount {n : ℕ} (h M : ℝ) (hist : PoissonHistoryQuery n → ℕ)
    (U : PhysicalCountQuery n) : ℕ :=
  ∑ j : Fin (⌈M/n⌉₊+1), hist (strictPriceHistoryProbe h
    ⟨j.val,⟨shiftedPoissonOffer j.val ⁻¹' U.val, shiftedOffer_measurable j.val U.property⟩⟩)

theorem lowerCheapCount_measurable {n : ℕ} (h M : ℝ) :
    Measurable (lowerCheapCount (n:=n) h M) :=
  measurable_pi_lambda _ fun _ => Finset.measurable_sum _ fun _ _ => measurable_pi_apply _

theorem actual_poisson_lower_cheap_counts_law {n : ℕ} (hn : 2≤n)
    {h M : ℝ} (hh : 0<h) (hh1 : h≤1) (hM : 0<M) :
    (unboundedPoissonTapeLaw n hn).map
      (lowerCheapCount h M ∘ poissonPriceSplitCounts (M/n) 0) =
    (poissonAuxLaw n h M).map (fun p (q : PhysicalCountQuery n) => poissonTapeCount q.val p) := by
  let P := unboundedPoissonTapeLaw n hn
  let Q := poissonAuxLaw n h M
  let N : ℕ := ⌈M/n⌉₊+1
  let W := earlyCheapRectangle n h M
  letI : IsProbabilityMeasure (unitPricePoissonStrip n) := unitPricePoissonStrip_probability hn
  letI : IsProbabilityMeasure P := unboundedPoissonTapeLaw_probability hn
  let C := lowerCheapCount (n:=n) h M ∘ poissonPriceSplitCounts (M/n) 0
  have hc : Measurable (poissonPriceSplitCounts (n:=n) (M/n) 0) :=
    measurable_pi_lambda _ fun q =>
      (poissonTapeCount_measurable _ (q.2.property.inter
        (poissonPriceSplit_measurable _ q.1 0))).comp (measurable_pi_apply q.1)
  have hC : Measurable C := (lowerCheapCount_measurable h M).comp hc
  have hB : W ⊆ physicalBoundedPrice n N := by
    intro z hz
    refine ⟨⟨hz.1.1,hz.1.2.trans hh1⟩,hz.2.1,hz.2.2.1,hz.2.2.2.trans ?_⟩
    exact (Nat.le_ceil (M/n)).trans (by exact_mod_cast (Nat.le_succ ⌈M/n⌉₊))
  obtain ⟨hκ,hν⟩ := earlyCheapRectangle_normalizes n hh.le hM.le
  have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hcE : (0:ℝ)<Fintype.card (CompleteEdge n) := by exact_mod_cast completeEdge_card_pos hn
  have hpos : (fullPhysicalOfferIntensity n).restrict W Set.univ ≠ 0 := by
    unfold W
    rw [hκ,cheapPoissonRate]
    exact_mod_cast (Real.toNNReal_pos.mpr (mul_pos (mul_pos hcE hh) (div_pos hM hnR))).ne'
  apply measure_map_count_code_from_finite_queries P Q C
    (fun p (q : PhysicalCountQuery n) => poissonTapeCount q.val p) hC
    (measurable_pi_lambda _ fun q => poissonTapeCount_measurable _ q.property)
  intro d u
  let U (j : Fin d) := (u j).val
  have E := physical_window_unbounded_tape_count_law hn W (earlyCheapRectangle_m n h M) hB
    id measurable_id hpos d U (fun j => (u j).property)
  dsimp only at E
  rw [Measure.map_id,hκ,hν,ENNReal.toNNReal_coe] at E
  refine (Measure.map_congr ?_).trans E.symm
  have HA (j : ℕ) : ∀ᵐ p ∂P, ∀ i : Fin (p j).1, ((p j).2 i).1 ≠ h :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => unitPricePoissonStrip n) j).quasiMeasurePreserving.ae
      (unitStripe_clock_avoids hn h)
  have HB : ∀ᵐ p ∂P, ∀ j, ∀ i : Fin (p j).1, ((p j).2 i).1 ≠ h := ae_all_iff.mpr HA
  filter_upwards [HB,unboundedPoissonTape_shifted_support hn] with p hneq hs
  funext j
  unfold C lowerCheapCount poissonPriceSplitCounts strictPriceHistoryProbe
  dsimp only [Function.comp_apply]
  apply Finset.sum_congr rfl
  intro i _
  unfold poissonTapeCount
  congr 1
  ext k
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_inter_iff,Set.mem_preimage]
  have hp := hs i.val k
  have ht := hp.1.1
  have hx : 0 < (shiftedPoissonOffer i.val ((p i.val).2 k)).2.2 := (Nat.cast_nonneg _).trans_lt hp.2.1
  have hh' := hneq i.val k
  simp only [W,earlyCheapRectangle,Set.mem_setOf_eq,Set.mem_prod,Set.mem_univ,true_and,
    Set.mem_Ioc,id_comp,U,poissonPriceSplit,Matrix.cons_val_zero,shiftedPoissonOffer]
  constructor
  · rintro ⟨⟨hu,hct⟩,hcx⟩
    exact ⟨⟨⟨ht,hct.le⟩,hx,hcx⟩,hu⟩
  · rintro ⟨⟨⟨ht',ht''⟩,hx',hx''⟩,hu⟩
    exact ⟨⟨hu,lt_of_le_of_ne ht'' hh'⟩,hx''⟩

def physicalLowerStripQuery {n : ℕ} (q : PoissonHistoryQuery n) :
    PhysicalCountQuery n :=
  ⟨{z | z.2.2 ∈ Set.Ioc (q.1:ℝ) (q.1+1:ℝ)} ∩
     (fun z : CheapPhysicalOffer n => (z.1,z.2.1,z.2.2-(q.1:ℝ))) ⁻¹' q.2.val,
   (measurableSet_Ioc.preimage (measurable_snd.comp measurable_snd)).inter
     (q.2.property.preimage
       (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
         ((measurable_snd.comp measurable_snd).sub measurable_const))))⟩

theorem shifted_offer_mem_physicalLowerStripQuery {n : ℕ} (q : PoissonHistoryQuery n)
    (j : ℕ) (z : CheapPhysicalOffer n) (hz : z.2.2 ∈ Set.Ioc (0:ℝ) 1) :
    shiftedPoissonOffer j z ∈ (physicalLowerStripQuery q).val ↔ j=q.1 ∧ z∈q.2.val := by
  change ((j:ℝ)+z.2.2 ∈ Set.Ioc (q.1:ℝ) ((q.1:ℝ)+1) ∧
      (z.1,z.2.1,(j:ℝ)+z.2.2-(q.1:ℝ))∈q.2.val) ↔ _
  constructor
  · rintro ⟨hb,hm⟩
    have eq : j=q.1 := by
      by_contra H
      rcases lt_or_gt_of_ne H with hj|hj
      · have hr : (j:ℝ)+1 ≤ q.1 := by exact_mod_cast (Nat.succ_le_of_lt hj)
        exact (not_lt_of_ge (show (j:ℝ)+z.2.2 ≤ q.1 by linarith [hz.2])) hb.1
      · have hr : (q.1:ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hj)
        exact (not_lt_of_ge hb.2) (show (q.1:ℝ)+1 < (j:ℝ)+z.2.2 by linarith [hz.1])
    subst j
    refine ⟨rfl,?_⟩
    simpa only [add_comm (q.1:ℝ),add_sub_cancel_right] using hm
  · rintro ⟨rfl,hm⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · linarith [hz.1]
    · linarith [hz.2]
    · simpa only [add_comm (q.1:ℝ),add_sub_cancel_right] using hm

theorem actual_lowerCheapCount_stripe {n : ℕ} (h M : ℝ)
    (p : UnboundedPoissonTape n) (t : ℝ) (ht : t≤h)
    (hs : ∀ j (i : Fin (p j).1), ((p j).2 i).2.2 ∈ Set.Ioc (0:ℝ) 1)
    (q : PoissonHistoryQuery n) :
    lowerCheapCount h M (poissonPriceSplitCounts (M/n) 0 p)
      (physicalLowerStripQuery (strictPriceHistoryProbe t q)) =
      poissonPriceSplitCounts (M/n) 0 p (strictPriceHistoryProbe t q) := by
  classical
  let N : ℕ := ⌈M/n⌉₊+1
  let F (j : Fin N) := poissonTapeCount
    (((shiftedPoissonOffer j.val) ⁻¹' (physicalLowerStripQuery (strictPriceHistoryProbe t q)).val ∩
      {z | z.1<h}) ∩ poissonPriceSplit (M/n) j.val 0) (p j.val)
  let B := poissonPriceSplitCounts (M/n) 0 p (strictPriceHistoryProbe t q)
  change ∑ j : Fin N, F j = B
  by_cases hq : q.1<N
  · let j₀ : Fin N := ⟨q.1,hq⟩
    rw [Finset.sum_eq_single j₀]
    · unfold F B poissonPriceSplitCounts poissonTapeCount
      congr 1
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_inter_iff,Set.mem_preimage]
      rw [shifted_offer_mem_physicalLowerStripQuery _ _ _ (hs q.1 i)]
      change ((q.1=q.1 ∧ ((p q.1).2 i ∈ q.2.val ∧ ((p q.1).2 i).1<t)) ∧
        ((p q.1).2 i).1<h) ∧ (p q.1).2 i ∈ poissonPriceSplit (M/n) q.1 0 ↔ _
      constructor
      · exact fun h => ⟨h.1.1.2,h.2⟩
      · exact fun h => ⟨⟨⟨rfl,h.1⟩,h.1.2.trans_le ht⟩,h.2⟩
    · intro j _ hj
      unfold F poissonTapeCount
      apply Finset.card_eq_zero.mpr
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      intro hi
      have E := (shifted_offer_mem_physicalLowerStripQuery _ _ _ (hs j.val i)).mp hi.1.1
      exact hj (Fin.ext E.1)
    · simp
  · have hB : B = 0 := by
      unfold B poissonPriceSplitCounts poissonTapeCount
      apply Finset.card_eq_zero.mpr
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
      intro hi
      have H : (q.1 : ℝ) + ((p q.1).2 i).2.2 ≤ M/n := hi.2
      have hceil : M/n ≤ (⌈M/n⌉₊ : ℝ) := Nat.le_ceil _
      have hq' : (⌈M/n⌉₊ : ℝ) ≤ q.1 := by exact_mod_cast (show ⌈M/n⌉₊ ≤ q.1 by omega)
      linarith [(hs q.1 i).1]
    rw [hB]
    apply Finset.sum_eq_zero
    intro j _
    unfold F poissonTapeCount
    apply Finset.card_eq_zero.mpr
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    intro hi
    have E := (shifted_offer_mem_physicalLowerStripQuery _ _ _ (hs j.val i)).mp hi.1.1
    exact hq (E.1 ▸ j.isLt)

def physicalCountConfiguration {n : ℕ}
    (p : PoissonRectangleSample (CheapPhysicalOffer n)) (U : PhysicalCountQuery n) : ℕ :=
  poissonTapeCount U.val p

def lowerCappedDecision {n : ℕ} (A : PoissonCountCausalRule n)
    (z : CheapPhysicalOffer n) (cheap : PhysicalCountQuery n → ℕ)
    (seed : PoissonHistoryQuery n → ℕ) : Bool :=
  A.decide (z, fun q => cheap (physicalLowerStripQuery (strictPriceHistoryProbe z.1 q)) +
    pricePastFromCounts z.1 seed q)

theorem lowerCappedDecision_actual {n : ℕ} (A : PoissonCountCausalRule n) (h M : ℝ)
    (p : UnboundedPoissonTape n) (z : CheapPhysicalOffer n) (ht : z.1≤h)
    (hs : ∀ j (i : Fin (p j).1), ((p j).2 i).2.2 ∈ Set.Ioc (0:ℝ) 1) :
    lowerCappedDecision A z (lowerCheapCount h M (poissonPriceSplitCounts (M/n) 0 p))
      (poissonPriceSplitCounts (M/n) 1 p) = A.accepts z p := by
  unfold lowerCappedDecision PoissonCountCausalRule.accepts
  congr 2
  funext q
  rw [actual_lowerCheapCount_stripe _ _ _ _ ht hs, pricePastFromCounts_actual,
    poisson_strict_past_counts_rejoin_price_regions (M/n) z.1 p q]

theorem measurable_filtered_physical_image_card {n k : ℕ}
    {X : Type*} [MeasurableSpace X] (a : X → Fin k → CheapPhysicalOffer n)
    (ha : ∀ i, Measurable (fun x => a x i))
    (Q : X → CheapPhysicalOffer n → Prop)
    (hQ : ∀ j, MeasurableSet {x | Q x (a x j)}) (I : Finset (Fin k)) :
    Measurable (fun x => ((I.image (a x)).filter (Q x)).card) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using (measurable_const : Measurable (fun _ : X => (0:ℕ)))
  | @insert i I hi ih =>
    let E : Set X := {x | Q x (a x i) ∧ a x i ∉ I.image (a x)}
    have heq (j : Fin k) : MeasurableSet {x | a x j = a x i} :=
      (poissonPhysicalOffer_measurable_diagonal n).preimage ((ha j).prodMk (ha i))
    have hx : MeasurableSet {x | a x i ∈ I.image (a x)} := by
      rw [show {x | a x i ∈ I.image (a x)} = ⋃ j ∈ I, {x | a x j = a x i} by
        ext x; simp only [Set.mem_setOf_eq,Set.mem_iUnion,Finset.mem_image,exists_prop]]
      exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => heq j
    have hE : MeasurableSet E := (hQ i).inter hx.compl
    have he (x : X) : (((insert i I).image (a x)).filter (Q x)).card =
        if x∈E then ((I.image (a x)).filter (Q x)).card + 1
        else ((I.image (a x)).filter (Q x)).card := by
      rw [Finset.image_insert]
      by_cases h : Q x (a x i)
      · rw [Finset.filter_insert,if_pos h]
        by_cases hm : a x i ∈ I.image (a x)
        · have h' := Finset.mem_filter.mpr ⟨hm,h⟩
          rw [Finset.insert_eq_of_mem h',if_neg (show x∉E from fun hx => hx.2 hm)]
        · have h' : a x i ∉ (I.image (a x)).filter (Q x) := fun h' => hm (Finset.mem_filter.mp h').1
          rw [Finset.card_insert_of_notMem h',if_pos (show x∈E from ⟨h,hm⟩)]
      · rw [Finset.filter_insert,if_neg h,if_neg (show x∉E from fun hx => h hx.1)]
    simp_rw [he]
    exact (ih.add measurable_const).piecewise hE ih

def lowerSeededVirtualRule {n : ℕ} (A : PoissonCountCausalRule n)
    (seed : PoissonHistoryQuery n → ℕ) : PoissonVirtualRule n :=
  fun z hist _ => lowerCappedDecision A z (fun U => (hist.filter (fun x => x∈U.val)).card) seed

theorem lowerSeededVirtualRule_joint_tape_measurable {n k : ℕ} (A : PoissonCountCausalRule n)
    (I : Finset (Fin k)) :
    Measurable (fun p : (PoissonHistoryQuery n → ℕ) × (CheapPhysicalOffer n ×
      (Fin k→CheapPhysicalOffer n)) =>
        lowerSeededVirtualRule A p.1 p.2.1 (I.image p.2.2) (initialPartition n)) := by
  let X := (PoissonHistoryQuery n → ℕ) × (CheapPhysicalOffer n × (Fin k→CheapPhysicalOffer n))
  let cur (p : X) := p.2.1
  let tape (p : X) := p.2.2
  have hc : Measurable cur := measurable_fst.comp measurable_snd
  have hv (i : Fin k) : Measurable (fun p => tape p i) :=
    (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
  have hH : Measurable (fun (p : X) (q : PoissonHistoryQuery n) =>
      ((I.image (tape p)).filter (fun x => x∈(physicalLowerStripQuery
        (strictPriceHistoryProbe (cur p).1 q)).val)).card + pricePastFromCounts (cur p).1 p.1 q) := by
    apply measurable_pi_lambda
    intro q
    have he (j : Fin k) : MeasurableSet {p : X | tape p j ∈ (physicalLowerStripQuery
          (strictPriceHistoryProbe (cur p).1 q)).val} := by
      let s (p : X) : CheapPhysicalOffer n := ((tape p j).1,(tape p j).2.1,
        (tape p j).2.2-(q.1:ℝ))
      have he (p : X) : tape p j ∈ (physicalLowerStripQuery (strictPriceHistoryProbe (cur p).1 q)).val ↔
          (tape p j).2.2 ∈ Set.Ioc (q.1:ℝ) ((q.1:ℝ)+1) ∧ s p ∈ q.2.val ∧ (tape p j).1 < (cur p).1 :=
        Iff.rfl
      have hs : Measurable s := (measurable_fst.comp (hv j)).prodMk
        ((measurable_fst.comp (measurable_snd.comp (hv j))).prodMk
          ((measurable_snd.comp (measurable_snd.comp (hv j))).sub measurable_const))
      simp_rw [he]
      exact (measurableSet_Ioc.preimage (measurable_snd.comp (measurable_snd.comp (hv j)))).inter
        ((q.2.property.preimage hs).inter (measurableSet_lt (measurable_fst.comp (hv j)) (measurable_fst.comp hc)))
    have hcheap := measurable_filtered_physical_image_card tape hv
      (fun p x => x∈(physicalLowerStripQuery (strictPriceHistoryProbe (cur p).1 q)).val) he I
    have hexp := (pricePastFromCounts_joint_measurable q).comp
      ((measurable_fst.comp hc).prodMk (measurable_fst : Measurable (Prod.fst : X → _)))
    exact hcheap.add hexp
  exact A.measurable_decide.comp (hc.prodMk hH)

theorem lowerSeededVirtualRule_tape_measurable {n : ℕ} (A : PoissonCountCausalRule n)
    (seed : PoissonHistoryQuery n → ℕ) : TapeMeasurablePoissonRule (lowerSeededVirtualRule A seed) := by
  intro k I
  let X := CheapPhysicalOffer n × ((Fin k→CheapPhysicalOffer n) × VirtualPartition n)
  have h : Measurable (fun p : X => (seed,p.1,p.2.1)) :=
    measurable_const.prodMk (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact (lowerSeededVirtualRule_joint_tape_measurable A I).comp h

theorem physicalCountConfiguration_actualCheapPastTape {n : ℕ} (h M : ℝ)
    (p : UnboundedPoissonTape n) (hs : ∀ j (i : Fin (p j).1),
      0 < ((p j).2 i).2.2) :
    physicalCountConfiguration (actualCheapPastTape h M h p) =
      lowerCheapCount h M (poissonPriceSplitCounts (M/n) 0 p) := by
  funext U
  let b : CheapPhysicalOffer n → ℕ → Bool := fun z _ => decide (z∈U.val)
  have hb : Measurable b := measurable_pi_lambda _ fun _ =>
    measurable_const.piecewise U.property measurable_const
  let a : FiniteBoolQuery := [(0,true)]
  have ha : finiteBoolQuerySet b a = U.val := by ext z; simp [finiteBoolQuerySet,b,a]
  have E := congrFun (actualCheapPastTape_count h M h p hb) a
  unfold tapeCountCode at E
  rw [ha] at E
  rw [physicalCountConfiguration,E]
  unfold earlyCheapHistoryCount lowerCheapCount poissonStrictPastCounts poissonPriceSplitCounts
  apply Finset.sum_congr rfl
  intro j _
  unfold poissonTapeCount
  congr 1
  ext i
  simp only [strictPriceHistoryProbe,Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_inter_iff,
    Set.mem_preimage,ha]
  have hpr : 0 < (j.val:ℝ) + ((p j.val).2 i).2.2 :=
    add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (hs j.val i)
  change ((((p j.val).2 i).1<h ∧ 0 < (j.val:ℝ) + ((p j.val).2 i).2.2 ∧
      (j.val:ℝ) + ((p j.val).2 i).2.2 ≤ M/n) ∧
      shiftedPoissonOffer j.val ((p j.val).2 i)∈U.val) ∧ ((p j.val).2 i).1<h ↔
      (shiftedPoissonOffer j.val ((p j.val).2 i)∈U.val ∧ ((p j.val).2 i).1<h) ∧
       (j.val:ℝ) + ((p j.val).2 i).2.2 ≤ M/n
  tauto

theorem lowerSeededVirtualRule_actualCheapPastTape {n : ℕ} (A : PoissonCountCausalRule n)
    (h M : ℝ) (p : UnboundedPoissonTape n) (z : CheapPhysicalOffer n) (ht : z.1≤h)
    (hs : ∀ j (i : Fin (p j).1), ((p j).2 i).2.2 ∈ Set.Ioc (0:ℝ) 1)
    (hd : Injective (actualCheapPastTape h M h p).2) (b : VirtualPartition n) :
    lowerSeededVirtualRule A (poissonPriceSplitCounts (M/n) 1 p)
      z (strictMarkedHistory Prod.fst (actualCheapPastTape h M h p).2 z.1) b = A.accepts z p := by
  let T := actualCheapPastTape h M h p
  let U (q : PoissonHistoryQuery n) := physicalLowerStripQuery (strictPriceHistoryProbe z.1 q)
  have H (q : PoissonHistoryQuery n) :
      ((strictMarkedHistory Prod.fst T.2 z.1).filter (fun x => x∈(U q).val)).card =
        physicalCountConfiguration T (U q) := by
    have F : ((strictMarkedHistory Prod.fst T.2 z.1).filter (fun x => x∈(U q).val)) =
        (Finset.univ.filter (fun i : Fin T.1 => T.2 i∈(U q).val)).image T.2 := by
      ext x
      simp only [strictMarkedHistory,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨⟨i,_,rfl⟩,hu⟩
        exact ⟨i,hu,rfl⟩
      · rintro ⟨i,hu,rfl⟩
        exact ⟨⟨i,hu.2.2,rfl⟩,hu⟩
    rw [F,Finset.card_image_of_injective _ hd]
    unfold physicalCountConfiguration poissonTapeCount
    congr 1
  change lowerCappedDecision A z
     (fun V => ((strictMarkedHistory Prod.fst T.2 z.1).filter (fun x => x∈V.val)).card)
     (poissonPriceSplitCounts (M/n) 1 p) = _
  unfold lowerCappedDecision
  have E := lowerCappedDecision_actual A h M p z ht hs
  unfold lowerCappedDecision at E
  rw [← E]
  congr 2
  funext q
  exact congrArg (fun k => k + pricePastFromCounts z.1 (poissonPriceSplitCounts (M/n) 1 p) q)
    ((H q).trans (congrFun (physicalCountConfiguration_actualCheapPastTape h M p (fun j i => (hs j i).1)) (U q)))

#print axioms lowerSeededVirtualRule_actualCheapPastTape
#print axioms physicalCountConfiguration_actualCheapPastTape
#print axioms lowerSeededVirtualRule_tape_measurable
#print axioms lowerSeededVirtualRule_joint_tape_measurable
#print axioms lowerCappedDecision_actual
#print axioms actual_lowerCheapCount_stripe
#print axioms shifted_offer_mem_physicalLowerStripQuery
#print axioms actual_poisson_lower_cheap_counts_law
end AABFluid
