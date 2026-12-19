import AABPoissonStripeSuperposition
open MeasureTheory ProbabilityTheory Set Function Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def fullPhysicalOfferIntensity (n : ℕ) : Measure (CheapPhysicalOffer n) :=
  (volume : Measure ℝ).prod ((Measure.count : Measure (CompleteEdge n)).prod (volume : Measure ℝ))

def physicalPriceStripe (n j : ℕ) : Set (CheapPhysicalOffer n) :=
  Set.Ioc 0 1 ×ˢ (Set.univ ×ˢ Set.Ioc (j:ℝ) (j+1))

theorem physicalPriceStripe_meas (n j : ℕ) : MeasurableSet (physicalPriceStripe n j) :=
  measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_Ioc)

theorem unit_price_stripe_intensity {n : ℕ} (hn : 2≤n) :
    (↑(cheapPoissonRate n 1 n):ℝ≥0∞) • cheapPhysicalClockFirstLaw n 1 n =
      (fullPhysicalOfferIntensity n).restrict (physicalPriceStripe n 0) := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have H := (cheapPoisson_clock_first_probability n (h:=1) (M:=n) (by norm_num) hp.le).map_eq
  change (cheapPoissonPointLaw n 1 n).map (clockFirstEquiv n) = cheapPhysicalClockFirstLaw n 1 n at H
  have hc : (↑(cheapPoissonRate n 1 n):ℝ≥0∞) ≠ 0 := by
    have h : 0 < cheapPoissonRate n 1 n := by
      unfold cheapPoissonRate
      apply Real.toNNReal_pos.mpr
      have he : 0 < Fintype.card (CompleteEdge n) := by
        have H : 0 < 2 * Fintype.card (CompleteEdge n) := by
          rw [completeEdge_card_double]
          exact Nat.sub_pos_of_lt (by simpa using Nat.mul_lt_mul_of_pos_left (show 1 < n by omega) (show 0 < n by omega))
        omega
      have he' : (0:ℝ) < Fintype.card (CompleteEdge n) := by exact_mod_cast he
      positivity
    exact_mod_cast h.ne'
  rw [← H,← Measure.map_smul]
  have E : (↑(cheapPoissonRate n 1 n):ℝ≥0∞) • cheapPoissonPointLaw n 1 n =
      cheapPoissonIntensity n 1 n := by
    unfold cheapPoissonPointLaw
    rw [smul_smul,ENNReal.mul_inv_cancel hc ENNReal.coe_ne_top,one_smul]
  rw [E,(cheapPoisson_clock_first n 1 n).map_eq]
  unfold poissonRawTime poissonRawLabelPrice fullPhysicalOfferIntensity physicalPriceStripe
  rw [div_self hp.ne', Nat.cast_zero,zero_add, ← Measure.restrict_univ (μ := (Measure.count : Measure (CompleteEdge n))),
    Measure.prod_restrict,Measure.prod_restrict]
  simp

theorem physical_shifted_stripe_intensity {n : ℕ} (hn : 2≤n) (j : ℕ) :
    ((↑(cheapPoissonRate n 1 n):ℝ≥0∞) • cheapPhysicalClockFirstLaw n 1 n).map
      (shiftedPoissonOffer j) =
      (fullPhysicalOfferIntensity n).restrict (physicalPriceStripe n j) := by
  rw [unit_price_stripe_intensity hn]
  let T : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (j:ℝ)
  let R : CheapPhysicalOffer n ≃ᵐ CheapPhysicalOffer n :=
    (MeasurableEquiv.refl ℝ).prodCongr ((MeasurableEquiv.refl (CompleteEdge n)).prodCongr T)
  have hR : (fullPhysicalOfferIntensity n).map R = fullPhysicalOfferIntensity n := by
    change (((volume : Measure ℝ).prod ((Measure.count : Measure (CompleteEdge n)).prod
      (volume : Measure ℝ))).map (Prod.map id (Prod.map id (fun x : ℝ => x+(j:ℝ))))) = _
    have hA : Measurable (fun x : ℝ => x+(j:ℝ)) := measurable_id.add_const _
    have hB : Measurable (Prod.map (id : CompleteEdge n→CompleteEdge n)
      (fun x : ℝ => x+(j:ℝ))) := measurable_id.prodMap hA
    rw [← Measure.map_prod_map _ _ measurable_id hB,
      ← Measure.map_prod_map _ _ measurable_id hA,
      Measure.map_id,Measure.map_id,map_add_right_eq_self]
    rfl
  have he : R ⁻¹' physicalPriceStripe n j = physicalPriceStripe n 0 := by
    ext x
    have H : j < x.2.2+(j:ℝ) ∧ x.2.2+(j:ℝ) ≤ (j:ℝ)+1 ↔ 0 < x.2.2 ∧ x.2.2 ≤ 1 := by
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    have E : R x = (x.1,x.2.1,x.2.2+(j:ℝ)) := rfl
    change R x ∈ physicalPriceStripe n j ↔ x ∈ physicalPriceStripe n 0
    rw [E]
    simp only [physicalPriceStripe,Set.mem_prod,Set.mem_univ,true_and,Set.mem_Ioc,Nat.cast_zero,zero_add]
    exact and_congr_right (fun _ => H)
  have hRE : (shiftedPoissonOffer (n:=n) j : CheapPhysicalOffer n→CheapPhysicalOffer n) = R := by
    funext z
    exact Prod.ext rfl (Prod.ext rfl (add_comm _ _))
  rw [hRE, ← he, ← R.restrict_map, hR]

def physicalBoundedPrice (n N : ℕ) : Set (CheapPhysicalOffer n) :=
  Set.Ioc 0 1 ×ˢ (Set.univ ×ˢ Set.Ioc 0 (N:ℝ))

theorem physical_bounded_price_stripe_sum (n N : ℕ) :
    (fullPhysicalOfferIntensity n).restrict (physicalBoundedPrice n N) =
      ∑ j ∈ Finset.range N, (fullPhysicalOfferIntensity n).restrict (physicalPriceStripe n j) := by
  induction N with
  | zero => simp [physicalBoundedPrice]
  | succ N ih =>
    have hN : (0:ℝ)≤N := Nat.cast_nonneg _
    have hS : physicalBoundedPrice n (N+1) = physicalBoundedPrice n N ∪ physicalPriceStripe n N := by
      ext x
      simp only [physicalBoundedPrice,physicalPriceStripe,Set.mem_prod,Set.mem_univ,true_and,
        Set.mem_union,Set.mem_Ioc,Nat.cast_add,Nat.cast_one]
      constructor
      · rintro ⟨ht,hp,h⟩
        by_cases H : x.2.2 ≤ (N:ℝ)
        · exact Or.inl ⟨ht,hp,H⟩
        · exact Or.inr ⟨ht,lt_of_not_ge H,h⟩
      · rintro (⟨ht,hp,h⟩ | ⟨ht,hp,h⟩)
        · exact ⟨ht,hp,by linarith⟩
        · exact ⟨ht,hN.trans_lt hp,h⟩
    have hd : Disjoint (physicalBoundedPrice n N) (physicalPriceStripe n N) := by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact (not_lt_of_ge hx.2.2.2) hy.2.2.1
    rw [hS, Measure.restrict_union hd (physicalPriceStripe_meas n N),
      Finset.sum_range_succ,ih]

theorem shiftedOffer_measurable {n : ℕ} (j : ℕ) :
    Measurable (shiftedPoissonOffer (n:=n) j) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (measurable_const.add (measurable_snd.comp measurable_snd)))

theorem physical_window_pushed_intensity_sum {n : ℕ} (hn : 2≤n) {N : ℕ}
    (W : Set (CheapPhysicalOffer n)) (hW : MeasurableSet W) (hWN : W ⊆ physicalBoundedPrice n N)
    (f : CheapPhysicalOffer n → CheapPhysicalOffer n) (hf : Measurable f) :
    ((fullPhysicalOfferIntensity n).restrict W).map f =
      ∑ j : Fin N, (↑(cheapPoissonRate n 1 n):ℝ≥0∞) •
        ((cheapPhysicalClockFirstLaw n 1 n).restrict (shiftedPoissonOffer j.val ⁻¹' W)).map
          (f ∘ shiftedPoissonOffer j.val) := by
  ext A hA
  rw [Measure.map_apply hf hA,Measure.restrict_apply (hf hA),Measure.finset_sum_apply _ _ A]
  let B := f ⁻¹' A ∩ W
  have hB : MeasurableSet B := (hf hA).inter hW
  have H : (fullPhysicalOfferIntensity n) B =
      (fullPhysicalOfferIntensity n).restrict (physicalBoundedPrice n N) B := by
    rw [Measure.restrict_apply hB,Set.inter_eq_left.mpr (Set.inter_subset_right.trans hWN)]
  change (fullPhysicalOfferIntensity n) B = _
  rw [H,physical_bounded_price_stripe_sum,Measure.finset_sum_apply _ _ B,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [← physical_shifted_stripe_intensity hn j.val,Measure.map_apply (shiftedOffer_measurable _) hB,
    Measure.smul_apply,Measure.smul_apply,Measure.map_apply (hf.comp (shiftedOffer_measurable _)) hA,
    Measure.restrict_apply ((hf.comp (shiftedOffer_measurable _)) hA)]
  rfl

theorem physical_window_stripe_count_law {n : ℕ} (hn : 2≤n) {N : ℕ}
    (W : Set (CheapPhysicalOffer n)) (hW : MeasurableSet W) (hWN : W ⊆ physicalBoundedPrice n N)
    (f : CheapPhysicalOffer n → CheapPhysicalOffer n) (hf : Measurable f)
    (hpos : (fullPhysicalOfferIntensity n).restrict W Set.univ ≠ 0)
    (d : ℕ) (U : Fin d→Set (CheapPhysicalOffer n)) (hU : ∀ j,MeasurableSet (U j)) :
    let κ := ((fullPhysicalOfferIntensity n).restrict W).map f
    (poissonRectangleLaw (κ Set.univ).toNNReal (normPoissonMeasure κ)).map
      (fun p j => poissonTapeCount (U j) p) =
      (Measure.pi (fun _ : Fin N => unitPricePoissonStrip n)).map
        (fun p j => ∑ i : Fin N,poissonTapeCount
          ((shiftedPoissonOffer i.val ⁻¹' W) ∩ ((f ∘ shiftedPoissonOffer i.val) ⁻¹' U j)) (p i)) := by
  let κ := ((fullPhysicalOfferIntensity n).restrict W).map f
  have hfinite : (fullPhysicalOfferIntensity n).restrict W Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ]
    apply (measure_mono hWN).trans_lt
    unfold physicalBoundedPrice fullPhysicalOfferIntensity
    rw [Measure.prod_prod,Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top)
  haveI : IsFiniteMeasure ((fullPhysicalOfferIntensity n).restrict W) := ⟨hfinite⟩
  have hκ0 : κ Set.univ ≠ 0 := by
    simpa [κ,Measure.map_apply hf MeasurableSet.univ] using hpos
  haveI : IsProbabilityMeasure (normPoissonMeasure κ) := normPoissonMeasure_probability κ hκ0
  have hp : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  letI (i : Fin N) : IsProbabilityMeasure ((fun _ : Fin N => cheapPhysicalClockFirstLaw n 1 n) i) :=
    cheapPhysicalClockFirstLaw_probability hn (by norm_num) hp
  intro
  change (poissonRectangleLaw (κ Set.univ).toNNReal (normPoissonMeasure κ)).map _ =
    (Measure.pi (fun _ : Fin N => unitPricePoissonStrip n)).map _
  unfold unitPricePoissonStrip poissonAuxLaw
  refine @poisson_superpose_pushed_window_counts (CheapPhysicalOffer n) (Fin N) _ _
    (κ Set.univ).toNNReal (normPoissonMeasure κ) inferInstance
    (fun _ : Fin N => cheapPoissonRate n 1 n) (fun _ : Fin N => cheapPhysicalClockFirstLaw n 1 n)
    (fun _ => cheapPhysicalClockFirstLaw_probability hn (by norm_num) hp)
    (fun i => shiftedPoissonOffer i.val ⁻¹' W) (fun i => shiftedOffer_measurable i.val hW)
    (fun i => f ∘ shiftedPoissonOffer i.val) (fun i => hf.comp (shiftedOffer_measurable i.val)) ?_ d U hU
  rw [normPoissonMeasure,smul_smul,ENNReal.coe_toNNReal (measure_ne_top κ _),
    ENNReal.mul_inv_cancel hκ0 (measure_ne_top κ _),one_smul]
  exact physical_window_pushed_intensity_sum hn W hW hWN f hf

theorem unboundedPoissonTape_fin_prefix {n : ℕ} (hn : 2≤n) (N : ℕ) :
    (unboundedPoissonTapeLaw n hn).map (fun s (i : Fin N) => s i.val) =
      Measure.pi (fun _ : Fin N => unitPricePoissonStrip n) := by
  letI : IsProbabilityMeasure (unitPricePoissonStrip n) := unitPricePoissonStrip_probability hn
  let R := Finset.range N
  let E : ↥R ≃ Fin N :=
    { toFun := fun i => ⟨i.val,Finset.mem_range.mp i.property⟩
      invFun := fun i => ⟨i.val,Finset.mem_range.mpr i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let H := MeasurableEquiv.piCongrLeft (fun _ : Fin N =>
    PoissonRectangleSample (CheapPhysicalOffer n)) E
  have hH : (Measure.pi (fun _ : R => unitPricePoissonStrip n)).map H =
      Measure.pi (fun _ : Fin N => unitPricePoissonStrip n) :=
    (measurePreserving_piCongrLeft (fun _ : Fin N => unitPricePoissonStrip n) E).map_eq
  rw [← hH, ← Measure.infinitePi_map_restrict (fun _ : ℕ => unitPricePoissonStrip n),
    Measure.map_map H.measurable (measurable_pi_lambda _ fun i : R => measurable_pi_apply i.val)]
  congr 1

theorem physical_window_unbounded_tape_count_law {n : ℕ} (hn : 2≤n) {N : ℕ}
    (W : Set (CheapPhysicalOffer n)) (hW : MeasurableSet W) (hWN : W ⊆ physicalBoundedPrice n N)
    (f : CheapPhysicalOffer n → CheapPhysicalOffer n) (hf : Measurable f)
    (hpos : (fullPhysicalOfferIntensity n).restrict W Set.univ ≠ 0)
    (d : ℕ) (U : Fin d→Set (CheapPhysicalOffer n)) (hU : ∀ j,MeasurableSet (U j)) :
    let κ := ((fullPhysicalOfferIntensity n).restrict W).map f
    (poissonRectangleLaw (κ Set.univ).toNNReal (normPoissonMeasure κ)).map
      (fun p j => poissonTapeCount (U j) p) =
      (unboundedPoissonTapeLaw n hn).map
        (fun p j => ∑ i : Fin N,poissonTapeCount
          ((shiftedPoissonOffer i.val ⁻¹' W) ∩ ((f ∘ shiftedPoissonOffer i.val) ⁻¹' U j)) (p i.val)) := by
  intro κ
  let G (p : Fin N→PoissonRectangleSample (CheapPhysicalOffer n)) (j : Fin d) :=
    ∑ i : Fin N,poissonTapeCount
      ((shiftedPoissonOffer i.val ⁻¹' W) ∩ ((f ∘ shiftedPoissonOffer i.val) ⁻¹' U j)) (p i)
  have hG : Measurable G := measurable_pi_lambda _ fun j => Finset.measurable_sum _ fun i _ =>
    (poissonTapeCount_measurable _ ((shiftedOffer_measurable i.val hW).inter
      ((hf.comp (shiftedOffer_measurable i.val)) (hU j)))).comp (measurable_pi_apply i)
  have hP : Measurable (fun p : UnboundedPoissonTape n => fun i : Fin N => p i.val) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply i.val
  have E := physical_window_stripe_count_law hn W hW hWN f hf hpos d U hU
  change (poissonRectangleLaw (κ Set.univ).toNNReal (normPoissonMeasure κ)).map
      (fun p j => poissonTapeCount (U j) p) = (Measure.pi (fun _ : Fin N => unitPricePoissonStrip n)).map G at E
  rw [← unboundedPoissonTape_fin_prefix hn N, Measure.map_map hG hP] at E
  exact E

#print axioms physical_window_unbounded_tape_count_law
#print axioms physical_window_stripe_count_law
#print axioms physical_window_pushed_intensity_sum
#print axioms physical_bounded_price_stripe_sum
#print axioms physical_shifted_stripe_intensity
end AABFluid
