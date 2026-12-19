import AABPoissonPhysicalStripe
open MeasureTheory ProbabilityTheory Set Function Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def clockFirstPhysicalLog (n : ℕ) (η : ℝ) (z : CheapPhysicalOffer n) : CheapPhysicalOffer n :=
  ((poissonCompletionClockMap n η (z.1,z.2.2)).1,z.2.1,
    (poissonCompletionClockMap n η (z.1,z.2.2)).2)

theorem clockFirstPhysicalLog_measurable (n : ℕ) (η : ℝ) : Measurable (clockFirstPhysicalLog n η) := by
  have H : Measurable (fun z : CheapPhysicalOffer n => poissonCompletionClockMap n η (z.1,z.2.2)) :=
    (poissonCompletionClockMap_meas n η).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact (measurable_fst.comp H).prodMk
    ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp H))

theorem rawOffer_clockFirst_intensity_preserving (n : ℕ) :
    MeasurePreserving (clockFirstEquiv n)
      ((Measure.count : Measure (CompleteEdge n)).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
      (fullPhysicalOfferIntensity n) := by
  let a := (Measure.count : Measure (CompleteEdge n))
  let b := (volume : Measure ℝ)
  let c := (volume : Measure ℝ)
  have h1 := (measurePreserving_prodAssoc a b c).symm
  have h2 : MeasurePreserving (Prod.map Prod.swap (id : ℝ→ℝ)) ((a.prod b).prod c) ((b.prod a).prod c) := by
    refine ⟨measurable_swap.prodMap measurable_id,?_⟩
    rw [← Measure.map_prod_map _ _ measurable_swap measurable_id,Measure.prod_swap,Measure.map_id]
  have h3 := measurePreserving_prodAssoc b a c
  exact h3.comp (h2.comp h1)

theorem clockFirstPhysicalLog_intensity {n : ℕ} (hn : 0<n) {η : ℝ} (hη : 0<η) :
    ((fullPhysicalOfferIntensity n).restrict {z | z.1 < 1}).map (clockFirstPhysicalLog n η) =
      ENNReal.ofReal (4/(n:ℝ)) • fullPhysicalOfferIntensity n := by
  let R := clockFirstEquiv n
  let μ := (Measure.count : Measure (CompleteEdge n)).prod
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
  let H : Set (CheapPhysicalOffer n) := {z | z.1 < 1}
  let V : Set (ℝ×ℝ) := {z | z.1 < 1}
  have hm := rawOffer_clockFirst_intensity_preserving n
  have hl : μ.restrict (R ⁻¹' H) = (Measure.count : Measure (CompleteEdge n)).prod
      (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict V) := by
    have E : R ⁻¹' H = Set.univ ×ˢ V := by
      ext z
      change ((R z).1 < 1) ↔ z.1 ∈ Set.univ ∧ z.2.1 < 1
      have hr : (R z).1 = z.2.1 := rfl
      simp [hr]
    rw [E]
    unfold μ
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have hcomm : clockFirstPhysicalLog n η ∘ R = R ∘ completionLogLabelMap n η := rfl
  change ((fullPhysicalOfferIntensity n).restrict H).map (clockFirstPhysicalLog n η) = _
  have hM : Measurable (completionLogLabelMap n η) :=
    measurable_fst.prodMk ((poissonCompletionClockMap_meas n η).comp measurable_snd)
  have E : fullPhysicalOfferIntensity n = μ.map R := hm.map_eq.symm
  conv_lhs => rw [E, R.restrict_map, Measure.map_map (clockFirstPhysicalLog_measurable n η) R.measurable,
    hcomm, ← Measure.map_map R.measurable hM, hl,
    completionLogLabel_all_borel_intensity hn hη, Measure.map_smul]
  rw [← E]

def logRepairRectangle (n : ℕ) (C : Finset (CompleteEdge n)) (T : ℝ) : Set (CheapPhysicalOffer n) :=
  Set.Ioc 0 T ×ˢ ((C : Set (CompleteEdge n)) ×ˢ Set.Ioc 0 1)

theorem logRepairRectangle_meas (n : ℕ) (C : Finset (CompleteEdge n)) (T : ℝ) :
    MeasurableSet (logRepairRectangle n C T) :=
  measurableSet_Ioc.prod (C.finite_toSet.measurableSet.prod measurableSet_Ioc)

def physicalRepairWindow (n : ℕ) (C : Finset (CompleteEdge n)) (η T : ℝ) :
    Set (CheapPhysicalOffer n) :=
  clockFirstPhysicalLog n η ⁻¹' logRepairRectangle n C T ∩ {z | z.1<1}

theorem physicalRepairWindow_meas (n : ℕ) (C : Finset (CompleteEdge n)) (η T : ℝ) :
    MeasurableSet (physicalRepairWindow n C η T) :=
  ((clockFirstPhysicalLog_measurable n η) (logRepairRectangle_meas n C T)).inter
    (measurableSet_lt measurable_fst measurable_const)

theorem repairWindow_log_intensity {n : ℕ} (hn : 0<n)
    (C : Finset (CompleteEdge n)) {η T : ℝ} (hη : 0<η) :
    ((fullPhysicalOfferIntensity n).restrict (physicalRepairWindow n C η T)).map
      (clockFirstPhysicalLog n η) =
      ENNReal.ofReal (4/(n:ℝ)) •
        (fullPhysicalOfferIntensity n).restrict (logRepairRectangle n C T) := by
  rw [physicalRepairWindow, ← Measure.restrict_restrict
    ((clockFirstPhysicalLog_measurable n η) (logRepairRectangle_meas n C T)),
    ← Measure.restrict_map (clockFirstPhysicalLog_measurable n η) (logRepairRectangle_meas n C T),
    clockFirstPhysicalLog_intensity hn hη, Measure.restrict_smul]

theorem physicalRepairWindow_bounded {n : ℕ} (hn : 0<n)
    (C : Finset (CompleteEdge n)) {η T : ℝ} (hη : 0<η) (hη1 : η≤1) :
    ∃ N : ℕ, physicalRepairWindow n C η T ⊆ physicalBoundedPrice n N := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4 / ((n:ℝ)*(η / Real.exp T)))
  refine ⟨N,?_⟩
  intro z hz
  have ht : z.1<1 := hz.2
  have hb : 0<1-z.1 := sub_pos.mpr ht
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hh : 0<η/(1-z.1) := div_pos hη hb
  have ht₁ : 0<Real.log (η/(1-z.1)) := hz.1.1.1
  have ht₂ : Real.log (η/(1-z.1))≤T := hz.1.1.2
  have hp₁ : 0<z.2.2/completionThreshold n z.1 := hz.1.2.2.1
  have hp₂ : z.2.2/completionThreshold n z.1≤1 := hz.1.2.2.2
  have ht0 : 0<z.1 := by
    rw [← Real.exp_lt_exp,Real.exp_zero,Real.exp_log hh,lt_div_iff₀ hb,one_mul] at ht₁
    linarith
  have hT : 0<completionThreshold n z.1 := by unfold completionThreshold; positivity
  rw [lt_div_iff₀ hT,zero_mul] at hp₁
  rw [div_le_iff₀ hT,one_mul] at hp₂
  have hq : η/Real.exp T ≤ 1-z.1 := by
    rw [← Real.exp_le_exp,Real.exp_log hh,div_le_iff₀ hb] at ht₂
    exact (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using ht₂)
  have hB : completionThreshold n z.1 ≤ 4/((n:ℝ)*(η/Real.exp T)) := by
    unfold completionThreshold
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hq hn'.le)
  exact ⟨⟨ht0,ht.le⟩,Set.mem_univ _,hp₁,(hp₂.trans hB).trans hN.le⟩

def repairWindowMarkLaw {n : ℕ} (C : Finset (CompleteEdge n)) :
    Measure (CompleteEdge n × ℝ) :=
  (normPoissonMeasure ((Measure.count : Measure (CompleteEdge n)).restrict C)).prod
    ((volume : Measure ℝ).restrict (Set.Ioc 0 1))

theorem repairWindow_mark_probability {n : ℕ} (C : Finset (CompleteEdge n)) (hC : C.Nonempty) :
    IsProbabilityMeasure (repairWindowMarkLaw C) := by
  have h (C : Finset (CompleteEdge n)) :
      ((Measure.count : Measure (CompleteEdge n)).restrict C) Set.univ = C.card := by
    rw [Measure.restrict_apply_univ,Measure.count_apply_finset]
  letI : IsProbabilityMeasure (normPoissonMeasure ((Measure.count : Measure (CompleteEdge n)).restrict C)) :=
    normPoissonMeasure_probability _ (by rw [h]; exact_mod_cast hC.card_pos.ne')
  letI : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) :=
    ⟨by rw [Measure.restrict_apply_univ,Real.volume_Ioc]; norm_num⟩
  unfold repairWindowMarkLaw
  infer_instance

theorem repairWindow_log_normalized_law {n : ℕ} (hn : 0<n)
    (C : Finset (CompleteEdge n)) (hC : C.Nonempty) {η T : ℝ} (hη : 0<η) (hT : 0<T) :
    let κ := ((fullPhysicalOfferIntensity n).restrict (physicalRepairWindow n C η T)).map
      (clockFirstPhysicalLog n η)
    κ Set.univ = ENNReal.ofReal ((4/(n:ℝ))*C.card*T) ∧
      normPoissonMeasure κ = (janossyTimeUniform T).prod (repairWindowMarkLaw C) := by
  intro κ
  let c := ENNReal.ofReal (4/(n:ℝ))
  let a := (volume : Measure ℝ).restrict (Set.Ioc 0 T)
  let b := (Measure.count : Measure (CompleteEdge n)).restrict C
  let d := (volume : Measure ℝ).restrict (Set.Ioc 0 1)
  have K : κ = c • a.prod (b.prod d) := by
    unfold κ
    rw [repairWindow_log_intensity hn C hη]
    unfold c a b d fullPhysicalOfferIntensity logRepairRectangle
    rw [Measure.prod_restrict,Measure.prod_restrict]
  have ha : a Set.univ = ENNReal.ofReal T := by unfold a; rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  have hb : b Set.univ = (C.card:ℝ≥0∞) := by unfold b; rw [Measure.restrict_apply_univ,Measure.count_apply_finset]
  have hd : d Set.univ = 1 := by unfold d; rw [Measure.restrict_apply_univ,Real.volume_Ioc]; norm_num
  have hmass : κ Set.univ = c * (ENNReal.ofReal T * (C.card:ℝ≥0∞)) := by
    rw [K,Measure.smul_apply,smul_eq_mul, ← Set.univ_prod_univ, Measure.prod_prod,
      ← Set.univ_prod_univ,Measure.prod_prod,ha,hb,hd,mul_one]
  have hc0 : c≠0 := by unfold c; positivity
  have hcT : c≠⊤ := ENNReal.ofReal_ne_top
  have hnT : ENNReal.ofReal T ≠ 0 := by simpa using hT
  have hb0 : (C.card:ℝ≥0∞)≠0 := by exact_mod_cast hC.card_pos.ne'
  constructor
  · rw [hmass, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hT.le]
    unfold c
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  · change normPoissonMeasure κ = ((ENNReal.ofReal T)⁻¹ • a).prod
      (((b Set.univ)⁻¹ • b).prod d)
    rw [normPoissonMeasure,hmass,K,hb]
    simp only [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul]
    congr 1
    rw [ENNReal.mul_inv (a:=c) (b:=ENNReal.ofReal T * (C.card:ℝ≥0∞)) (Or.inl hc0) (Or.inl hcT)]
    rw [show c⁻¹ * (ENNReal.ofReal T * (C.card:ℝ≥0∞))⁻¹ * c =
      c⁻¹ * c * (ENNReal.ofReal T * (C.card:ℝ≥0∞))⁻¹ by ac_rfl,
      ENNReal.inv_mul_cancel hc0 hcT,one_mul]
    rw [ENNReal.mul_inv (a:=ENNReal.ofReal T) (b:=(C.card:ℝ≥0∞))
      (Or.inl hnT) (Or.inl ENNReal.ofReal_ne_top),mul_comm]

theorem physical_repair_window_marked_Poisson_count_law {n : ℕ} (hn : 2≤n)
    (C : Finset (CompleteEdge n)) (hC : C.Nonempty)
    {η T : ℝ} (hη : 0<η) (hη1 : η≤1) (hT : 0<T) :
    ∃ N : ℕ, ∀ d : ℕ, ∀ U : Fin d→Set (CheapPhysicalOffer n),
      (∀ j,MeasurableSet (U j)) →
      (poissonRectangleLaw ((4/(n:ℝ)*C.card*T).toNNReal)
        ((janossyTimeUniform T).prod (repairWindowMarkLaw C))).map
          (fun p j => poissonTapeCount (U j) p) =
      (unboundedPoissonTapeLaw n hn).map
        (fun p j => ∑ i : Fin N, poissonTapeCount
          ((shiftedPoissonOffer i.val ⁻¹' physicalRepairWindow n C η T) ∩
            ((clockFirstPhysicalLog n η ∘ shiftedPoissonOffer i.val) ⁻¹' U j)) (p i.val)) := by
  have hn0 : 0<n := by omega
  obtain ⟨N,hN⟩ := physicalRepairWindow_bounded hn0 C hη hη1 (T:=T)
  refine ⟨N,?_⟩
  intro d U hU
  let W := physicalRepairWindow n C η T
  let f := clockFirstPhysicalLog n η
  let κ := ((fullPhysicalOfferIntensity n).restrict W).map f
  have hκ := repairWindow_log_normalized_law hn0 C hC hη hT
  change κ Set.univ = ENNReal.ofReal (4/(n:ℝ)*C.card*T) ∧
    normPoissonMeasure κ = (janossyTimeUniform T).prod (repairWindowMarkLaw C) at hκ
  have h0 : κ Set.univ ≠ 0 := by
    rw [hκ.1]
    apply ENNReal.ofReal_ne_zero_iff.mpr
    have hc' : (0:ℝ)<C.card := by exact_mod_cast hC.card_pos
    have hn' : (0:ℝ)<n := by exact_mod_cast hn0
    positivity
  have hpos : (fullPhysicalOfferIntensity n).restrict W Set.univ ≠ 0 := by
    simpa [κ,Measure.map_apply (clockFirstPhysicalLog_measurable n η) MeasurableSet.univ,
      f,Set.preimage_univ] using h0
  have E := physical_window_unbounded_tape_count_law hn W
    (physicalRepairWindow_meas n C η T) hN f (clockFirstPhysicalLog_measurable n η) hpos d U hU
  dsimp only at E
  change (poissonRectangleLaw (κ Set.univ).toNNReal (normPoissonMeasure κ)).map _ = _ at E
  rw [hκ.1,hκ.2] at E
  simpa [ENNReal.ofReal] using E

#print axioms physical_repair_window_marked_Poisson_count_law
#print axioms repairWindow_log_normalized_law
#print axioms repairWindow_log_intensity
#print axioms physicalRepairWindow_bounded
end AABFluid
