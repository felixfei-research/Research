import Mathlib.MeasureTheory.Function.Floor
import AABPoissonFixedCut
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

theorem poisson_two_region_count_marginals {X J : Type*} [MeasurableSpace X]
    (r : ℝ≥0) (ν : Measure X) [IsProbabilityMeasure ν]
    (S : Fin 2 → Set X) (hS : ∀ i, MeasurableSet (S i))
    (hd : Set.PairwiseDisjoint Set.univ S)
    (U : J → Set X) (hU : ∀ j,MeasurableSet (U j)) :
    let μ := poissonRectangleLaw r ν
    let C (i : Fin 2) (p : PoissonRectangleSample X) (j : J) :=
      poissonTapeCount (U j ∩ S i) p
    μ.map (fun p => (C 0 p,C 1 p)) = (μ.map (C 0)).prod (μ.map (C 1)) := by
  dsimp only
  let μ := poissonRectangleLaw r ν
  let C (i : Fin 2) (p : PoissonRectangleSample X) (j : J) :=
    poissonTapeCount (U j ∩ S i) p
  change μ.map (fun p => (C 0 p,C 1 p)) = (μ.map (C 0)).prod (μ.map (C 1))
  haveI : IsProbabilityMeasure μ := poissonRectangleLaw_probability r ν
  have hm (i : Fin 2) : Measurable (C i) := measurable_pi_lambda _ fun q =>
    poissonTapeCount_measurable _ ((hU q).inter (hS i))
  have Hnull (i : Fin 2) (hz : ν (S i) = 0) :
      C i =ᵐ[μ] fun _ _ => 0 := by
    have hμ : ∀ᵐ p ∂μ, ∀ j, p.2 j ∈ (S i)ᶜ :=
      poissonRectangleLaw_marks_support r ν (S i)ᶜ (hS i).compl
        (ae_iff.mpr (by simpa using hz))
    filter_upwards [hμ] with p hp
    funext q
    simp [C, poissonTapeCount, show ∀ j : Fin p.1, ¬ p.2 j ∈ U q ∩ S i from
      fun j h => hp j h.2]
    exact fun {_} _ => hp _
  by_cases H0 : ν (S 0) = 0
  · have H := Hnull 0 H0
    rw [Measure.map_congr (H.prodMk (EventuallyEq.rfl : C 1 =ᵐ[μ] C 1)), Measure.map_congr H]
    rw [Measure.map_const, measure_univ, one_smul, Measure.dirac_prod]
    change _ = (μ.map (C 1)).map (fun a => ((fun _ : J => 0), id a))
    rw [
      Measure.map_map (measurable_const.prodMk measurable_id) (hm 1)]
    rfl
  by_cases H1 : ν (S 1) = 0
  · have H := Hnull 1 H1
    rw [Measure.map_congr ((EventuallyEq.rfl : C 0 =ᵐ[μ] C 0).prodMk H), Measure.map_congr H]
    rw [Measure.map_const, measure_univ, one_smul, Measure.prod_dirac]
    change _ = (μ.map (C 0)).map (fun a => (id a, (fun _ : J => 0)))
    rw [
      Measure.map_map (measurable_id.prodMk measurable_const) (hm 0)]
    rfl
  have hs (i : Fin 2) : ν (S i) ≠ 0 := by fin_cases i <;> assumption
  let M (i : Fin 2) := (restrictedPoissonLaw r ν (S i)).map (C i)
  haveI (i : Fin 2) : IsProbabilityMeasure (M i) := by
    letI := restrictedPoissonLaw_probability r ν (S i) (hs i)
    exact Measure.isProbabilityMeasure_map (hm i).aemeasurable
  have E : μ.map (fun p => (C 0 p,C 1 p)) = (M 0).prod (M 1) :=
    poisson_two_region_configuration_product r ν S hS hs hd U hU
  have E0 := congrArg (fun m : Measure ((J→ℕ) × (J→ℕ)) => m.map Prod.fst) E
  have E1 := congrArg (fun m : Measure ((J→ℕ) × (J→ℕ)) => m.map Prod.snd) E
  dsimp only at E0 E1
  rw [Measure.map_map measurable_fst ((hm 0).prodMk (hm 1)), Measure.map_fst_prod,
    measure_univ, one_smul] at E0
  rw [Measure.map_map measurable_snd ((hm 0).prodMk (hm 1)), Measure.map_snd_prod,
    measure_univ, one_smul] at E1
  exact E.trans (congrArg₂ Measure.prod E0.symm E1.symm)


local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤

def poissonPriceSplit {n : ℕ} (cap : ℝ) (j : ℕ) : Fin 2 → Set (CheapPhysicalOffer n) :=
  ![{z | (j:ℝ)+z.2.2 ≤ cap}, {z | cap < (j:ℝ)+z.2.2}]

def poissonPriceSplitCounts {n : ℕ} (cap : ℝ) (i : Fin 2) (p : UnboundedPoissonTape n)
    (q : PoissonHistoryQuery n) : ℕ :=
  poissonTapeCount (q.2.val ∩ poissonPriceSplit cap q.1 i) (p q.1)

theorem poissonPriceSplit_measurable {n : ℕ} (cap : ℝ) (j : ℕ) (i : Fin 2) :
    MeasurableSet (poissonPriceSplit (n:=n) cap j i) := by
  have h := (measurable_const.add (measurable_snd.comp measurable_snd :
    Measurable (fun z : CheapPhysicalOffer n => z.2.2)) :
    Measurable (fun z : CheapPhysicalOffer n => (j:ℝ)+z.2.2))
  fin_cases i
  · exact measurableSet_le h measurable_const
  · exact measurableSet_lt measurable_const h

theorem poissonPriceSplit_disjoint {n : ℕ} (cap : ℝ) (j : ℕ) :
    Set.PairwiseDisjoint Set.univ (poissonPriceSplit (n:=n) cap j) := by
  intro i _ k _ hik
  fin_cases i <;> fin_cases k
  · exact (hik rfl).elim
  · exact Set.disjoint_left.mpr (fun z hz hy => (not_lt_of_ge (show (j:ℝ)+z.2.2 ≤ cap from hz)) (show cap < (j:ℝ)+z.2.2 from hy))
  · exact Set.disjoint_left.mpr (fun z hz hy => (not_lt_of_ge (show (j:ℝ)+z.2.2 ≤ cap from hy)) (show cap < (j:ℝ)+z.2.2 from hz))
  · exact (hik rfl).elim

theorem unbounded_poisson_price_split_configurations {n : ℕ} (hn : 2≤n) (cap : ℝ) :
    IndepFun (poissonPriceSplitCounts (n:=n) cap 0) (poissonPriceSplitCounts (n:=n) cap 1)
      (unboundedPoissonTapeLaw n hn) := by
  let U := {s : Set (CheapPhysicalOffer n) // MeasurableSet s}
  let r := cheapPoissonRate n 1 n
  let ν := cheapPhysicalClockFirstLaw n 1 n
  let S := poissonPriceSplit (n:=n) cap
  let C (j : ℕ) (i : Fin 2) (p : PoissonRectangleSample (CheapPhysicalOffer n)) (q : U) :=
    poissonTapeCount (q.val ∩ S j i) p
  let F (j : ℕ) (p : PoissonRectangleSample (CheapPhysicalOffer n)) := (C j 0 p, C j 1 p)
  let M (j : ℕ) (i : Fin 2) := (unitPricePoissonStrip n).map (C j i)
  have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  haveI : IsProbabilityMeasure ν := cheapPhysicalClockFirstLaw_probability hn (by norm_num) hn'
  letI : IsProbabilityMeasure (unitPricePoissonStrip n) := unitPricePoissonStrip_probability hn
  have hm (j : ℕ) (i : Fin 2) : Measurable (C j i) := measurable_pi_lambda _ fun q =>
    poissonTapeCount_measurable _ (q.property.inter (poissonPriceSplit_measurable cap j i))
  haveI (j : ℕ) (i : Fin 2) : IsProbabilityMeasure (M j i) :=
    Measure.isProbabilityMeasure_map (hm j i).aemeasurable
  have hf (j : ℕ) : Measurable (F j) := (hm j 0).prodMk (hm j 1)
  have H (j : ℕ) : (unitPricePoissonStrip n).map (F j) = (M j 0).prod (M j 1) :=
    poisson_two_region_count_marginals r ν (S j) (poissonPriceSplit_measurable cap j)
      (poissonPriceSplit_disjoint cap j) (fun q : U => q.val) Subtype.property
  let A := unboundedPoissonTapeLaw n hn
  let V : (ℕ → ((U → ℕ) × (U → ℕ))) → (ℕ → U → ℕ) × (ℕ → U → ℕ) :=
    fun p => ((fun j => (p j).1), (fun j => (p j).2))
  let K : (ℕ → U → ℕ) → PoissonHistoryQuery n → ℕ := fun p q => p q.1 q.2
  have hv : Measurable V := (measurable_pi_lambda _ fun j =>
    measurable_fst.comp (measurable_pi_apply j)).prodMk (measurable_pi_lambda _ fun j =>
    measurable_snd.comp (measurable_pi_apply j))
  have hk : Measurable K := measurable_pi_lambda _ fun q =>
    (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
  have hh : Measurable (fun p : UnboundedPoissonTape n => fun j => F j (p j)) :=
    measurable_pi_lambda _ fun j => (hf j).comp (measurable_pi_apply j)
  have H1 : A.map (fun p : UnboundedPoissonTape n => fun j => F j (p j)) =
      Measure.infinitePi (fun j : ℕ => (M j 0).prod (M j 1)) := by
    unfold A unboundedPoissonTapeLaw
    rw [Measure.infinitePi_map_pi (fun _ => unitPricePoissonStrip n) hf]
    simp_rw [H]
  have H2 := congrArg (fun m => m.map V) H1
  dsimp only at H2
  rw [Measure.map_map hv hh, infinite_configurations_split] at H2
  have hi : IndepFun (fun p : (ℕ → U → ℕ) × (ℕ → U → ℕ) => K p.1)
      (fun p => K p.2) ((Measure.infinitePi fun j : ℕ => M j 0).prod
        (Measure.infinitePi fun j : ℕ => M j 1)) := indepFun_prod hk hk
  rw [← H2] at hi
  have hh' : Measurable (V ∘ (fun (p : UnboundedPoissonTape n) j => F j (p j))) := hv.comp hh
  have ha : AEMeasurable (V ∘ (fun (p : UnboundedPoissonTape n) j => F j (p j))) A :=
    hh'.aemeasurable
  haveI : IsProbabilityMeasure A := unboundedPoissonTapeLaw_probability hn
  haveI : IsProbabilityMeasure (A.map (V ∘ (fun (p : UnboundedPoissonTape n) j => F j (p j)))) :=
    Measure.isProbabilityMeasure_map ha
  have hi' := (indepFun_iff_map_prod_eq_prod_map_map
    (hk.comp measurable_fst).aemeasurable (hk.comp measurable_snd).aemeasurable).mp hi
  rw [Measure.map_map ((hk.comp measurable_fst).prodMk (hk.comp measurable_snd)) hh',
    Measure.map_map (hk.comp measurable_fst) hh', Measure.map_map (hk.comp measurable_snd) hh'] at hi'
  exact (indepFun_iff_map_prod_eq_prod_map_map
    ((hk.comp measurable_fst).comp hh').aemeasurable
    ((hk.comp measurable_snd).comp hh').aemeasurable).mpr hi'
def strictPriceHistoryProbe {n : ℕ} (t : ℝ) (q : PoissonHistoryQuery n) :
    PoissonHistoryQuery n :=
  (q.1, ⟨q.2.val ∩ {z | z.1 < t},q.2.property.inter
    (measurableSet_lt measurable_fst measurable_const)⟩)

theorem poisson_strict_past_counts_rejoin_price_regions {n : ℕ} (cap t : ℝ)
    (p : UnboundedPoissonTape n) (q : PoissonHistoryQuery n) :
    poissonStrictPastCounts t p q =
      poissonPriceSplitCounts cap 0 p (strictPriceHistoryProbe t q) +
      poissonPriceSplitCounts cap 1 p (strictPriceHistoryProbe t q) := by
  unfold poissonStrictPastCounts poissonPriceSplitCounts strictPriceHistoryProbe
  dsimp only
  unfold poissonTapeCount
  classical
  simp only [Finset.card_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : (p q.1).2 i ∈ q.2.val ∩ {z | z.1 < t}
  · by_cases hc : (q.1:ℝ) + ((p q.1).2 i).2.2 ≤ cap
    · have h0 : (p q.1).2 i ∈ poissonPriceSplit cap q.1 0 := hc
      have h1 : (p q.1).2 i ∉ poissonPriceSplit cap q.1 1 := not_lt_of_ge hc
      simp [hi,h0,h1]
    · have h0 : (p q.1).2 i ∉ poissonPriceSplit cap q.1 0 := hc
      have h1 : (p q.1).2 i ∈ poissonPriceSplit cap q.1 1 := lt_of_not_ge hc
      simp [hi,h0,h1]
  · simp [hi]

def pricePastFromCounts {n : ℕ} (t : ℝ) (H : PoissonHistoryQuery n → ℕ)
    (q : PoissonHistoryQuery n) : ℕ :=
  Nat.floor (ENNReal.toReal (⨆ r : ℚ, if (r:ℝ)<t then (H (strictPriceHistoryProbe (r:ℝ) q):ℝ≥0∞) else 0))

theorem pricePastFromCounts_joint_measurable {n : ℕ} (q : PoissonHistoryQuery n) :
    Measurable (fun p : ℝ × (PoissonHistoryQuery n → ℕ) => pricePastFromCounts p.1 p.2 q) := by
  apply Nat.measurable_floor.comp
  apply ENNReal.measurable_toReal.comp
  apply Measurable.iSup
  intro r
  exact (measurable_from_top.comp ((measurable_pi_apply (strictPriceHistoryProbe (r:ℝ) q)).comp
    measurable_snd)).piecewise (measurableSet_lt measurable_const measurable_fst) measurable_const

theorem pricePastFromCounts_actual {n : ℕ} (cap t : ℝ) (i : Fin 2)
    (p : UnboundedPoissonTape n) (q : PoissonHistoryQuery n) :
    pricePastFromCounts t (poissonPriceSplitCounts cap i p) q =
      poissonPriceSplitCounts cap i p (strictPriceHistoryProbe t q) := by
  let k (a : ℝ) := poissonPriceSplitCounts cap i p (strictPriceHistoryProbe a q)
  let I₀ (a : ℝ) : Finset (Fin (p q.1).1) := Finset.univ.filter
    (fun j => (p q.1).2 j ∈ (strictPriceHistoryProbe a q).2.val ∩ poissonPriceSplit cap q.1 i)
  have hk (a : ℝ) : k a = (I₀ a).card := by
    unfold k I₀ poissonPriceSplitCounts poissonTapeCount strictPriceHistoryProbe
    congr 1
    ext j
    simp
  have hmono : Monotone k := by
    intro a b hab
    rw [hk, hk]
    unfold I₀
    apply Finset.card_le_card
    intro z hz
    rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1,⟨⟨hz.2.1.1,hz.2.1.2.trans_le hab⟩,hz.2.2⟩⟩
  let I := I₀ t
  have hr : ∃ r : ℚ, (r:ℝ)<t ∧ k (r:ℝ) = k t := by
    by_cases hI : I.Nonempty
    · let f : Fin (p q.1).1 → ℝ := fun j => ((p q.1).2 j).1
      have hf : I.sup' hI f < t := (Finset.sup'_lt_iff hI).mpr fun j hj =>
        (Finset.mem_filter.mp hj).2.1.2
      obtain ⟨r,hr,hrt⟩ := exists_rat_btwn hf
      refine ⟨r,hrt,le_antisymm (hmono hrt.le) ?_⟩
      rw [hk, hk]
      unfold I₀
      apply Finset.card_le_card
      intro j hj
      have hs := (Finset.mem_filter.mp hj)
      exact Finset.mem_filter.mpr ⟨hs.1,⟨⟨hs.2.1.1,
        (Finset.le_sup' f hj).trans_lt hr⟩,hs.2.2⟩⟩
    · obtain ⟨r,hr⟩ := exists_rat_lt t
      have hzero : k t = 0 := (hk t).trans (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hI))
      exact ⟨r,hr,by have H := hmono hr.le; omega⟩
  obtain ⟨r,hr,he⟩ := hr
  have E : (⨆ a : ℚ, if (a:ℝ)<t then (k (a:ℝ):ℝ≥0∞) else 0) = (k t:ℝ≥0∞) := by
    refine le_antisymm (iSup_le fun a => ?_) ?_
    · split_ifs with ha
      · exact_mod_cast hmono ha.le
      · exact zero_le _
    · simpa [hr,he] using (le_iSup (fun a : ℚ => if (a:ℝ)<t then (k (a:ℝ):ℝ≥0∞) else 0) r)
  change Nat.floor (ENNReal.toReal (⨆ a : ℚ, if (a:ℝ)<t then (k (a:ℝ):ℝ≥0∞) else 0)) = k t
  rw [E,ENNReal.toReal_natCast,Nat.floor_natCast]

def seededPriceSplitDecision {n : ℕ} (A : PoissonCountCausalRule n)
    (z : CheapPhysicalOffer n) (cheap expensive : PoissonHistoryQuery n → ℕ) : Bool :=
  A.decide (z, fun q => pricePastFromCounts z.1 cheap q + pricePastFromCounts z.1 expensive q)

attribute [local irreducible] pricePastFromCounts

theorem seededPriceSplitDecision_joint_measurable {n : ℕ} (A : PoissonCountCausalRule n) :
    Measurable (fun p : CheapPhysicalOffer n × ((PoissonHistoryQuery n → ℕ) ×
      (PoissonHistoryQuery n → ℕ)) => seededPriceSplitDecision A p.1 p.2.1 p.2.2) := by
  let X := CheapPhysicalOffer n × ((PoissonHistoryQuery n → ℕ) × (PoissonHistoryQuery n → ℕ))
  have hz : Measurable (fun p : X => p.1) := measurable_fst
  have h : Measurable (fun (p : X) q => pricePastFromCounts p.1.1 p.2.1 q + pricePastFromCounts p.1.1 p.2.2 q) := by
    apply measurable_pi_lambda
    intro q
    have hl : Measurable (fun p : X => (p.1.1,p.2.1)) :=
      (measurable_fst.comp hz).prodMk (measurable_fst.comp measurable_snd)
    have hr : Measurable (fun p : X => (p.1.1,p.2.2)) :=
      (measurable_fst.comp hz).prodMk (measurable_snd.comp measurable_snd)
    exact ((pricePastFromCounts_joint_measurable q).comp hl).add ((pricePastFromCounts_joint_measurable q).comp hr)
  exact A.measurable_decide.comp (hz.prodMk h)

theorem seededPriceSplitDecision_exact {n : ℕ} (A : PoissonCountCausalRule n)
    (cap : ℝ) (z : CheapPhysicalOffer n) (p : UnboundedPoissonTape n) :
    seededPriceSplitDecision A z (poissonPriceSplitCounts cap 0 p)
      (poissonPriceSplitCounts cap 1 p) = A.accepts z p := by
  unfold seededPriceSplitDecision PoissonCountCausalRule.accepts
  congr 2
  funext q
  rw [pricePastFromCounts_actual, pricePastFromCounts_actual,
    poisson_strict_past_counts_rejoin_price_regions cap z.1 p q]

#print axioms seededPriceSplitDecision_exact
#print axioms seededPriceSplitDecision_joint_measurable
#print axioms pricePastFromCounts_actual
#print axioms pricePastFromCounts_joint_measurable
#print axioms poisson_strict_past_counts_rejoin_price_regions
#print axioms unbounded_poisson_price_split_configurations
end AABFluid
