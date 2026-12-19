import AABPoissonActualLateExhaustion
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 950000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem physicalRepair_log_lt_iff {η T t : ℝ} (hη : 0<η) (ht : t<1) :
    Real.log (η/(1-t)) < T ↔ t<physicalLateTime η T := by
  unfold physicalLateTime
  rw [← Real.exp_lt_exp,Real.exp_log (div_pos hη (sub_pos.mpr ht)),div_lt_iff₀ (sub_pos.mpr ht)]
  have hE : Real.exp (-T) = (Real.exp T)⁻¹ := Real.exp_neg T
  rw [hE,← div_eq_mul_inv]
  rw [lt_sub_iff_add_lt,add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (Real.exp_pos T)]
  rw [mul_comm]

theorem physicalRepair_log_le_iff {η T t : ℝ} (hη : 0<η) (ht : t<1) :
    Real.log (η/(1-t)) ≤ T ↔ t≤physicalLateTime η T := by
  unfold physicalLateTime
  rw [← Real.exp_le_exp,Real.exp_log (div_pos hη (sub_pos.mpr ht)),div_le_iff₀ (sub_pos.mpr ht)]
  have hE : Real.exp (-T) = (Real.exp T)⁻¹ := Real.exp_neg T
  rw [hE,← div_eq_mul_inv]
  rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ (Real.exp_pos T)]
  rw [mul_comm]

theorem physicalRepairWindow_eq_inclusive {n : ℕ} (hn : 0<n) {η T : ℝ} (hη : 0<η)
    (z : CheapPhysicalOffer n) :
    z∈physicalRepairWindow n Finset.univ η T ↔
      z∈physicalRepairAcceptWindow n η ∧ z.1≤physicalLateTime η T := by
  by_cases ht : z.1<1
  · have hE : 0 < Real.log (η/(1-z.1)) ↔ 1-η<z.1 := by
      rw [← Real.exp_lt_exp,Real.exp_zero,Real.exp_log (div_pos hη (sub_pos.mpr ht)),
        lt_div_iff₀ (sub_pos.mpr ht),one_mul]
      constructor <;> intro H <;> linarith
    have hTh : 0 < completionThreshold n z.1 := by
      unfold completionThreshold
      have hn' : (0:ℝ)<n := by exact_mod_cast hn
      exact div_pos (by norm_num) (mul_pos hn' (sub_pos.mpr ht))
    change ((0 < Real.log (η/(1-z.1)) ∧ Real.log (η/(1-z.1))≤T) ∧
      z.2.1∈(Finset.univ : Finset (CompleteEdge n)) ∧
        (0<z.2.2/completionThreshold n z.1 ∧ z.2.2/completionThreshold n z.1≤1)) ∧ z.1<1 ↔ _
    rw [hE,physicalRepair_log_le_iff hη ht,lt_div_iff₀ hTh,div_le_iff₀ hTh,zero_mul,one_mul]
    simp only [Finset.mem_univ,true_and,ht,and_true,physicalRepairAcceptWindow,Set.mem_setOf_eq,
      Set.mem_Ioc,completionThreshold]
    tauto
  · exact ⟨fun H => (ht H.2).elim,fun H => (ht H.1.2.1).elim⟩

theorem unbounded_poisson_no_deterministic_clocks {n : ℕ} (hn : 2≤n) (f : ℕ→ℝ) :
    ∀ᵐ p ∂unboundedPoissonTapeLaw n hn, ∀ T j, ∀ i : Fin (p j).1, ((p j).2 i).1≠f T := by
  letI := unitPricePoissonStrip_probability hn
  apply ae_all_iff.mpr
  intro T
  apply ae_all_iff.mpr
  intro j
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => unitPricePoissonStrip n) j).quasiMeasurePreserving.ae
    (unitStripe_clock_avoids hn (f T))

theorem physicalRepairWindow_actual_strict_horizons_ae {n : ℕ} (hn : 2≤n) {η : ℝ} (hη : 0<η) :
    ∀ᵐ p ∂unboundedPoissonTapeLaw n hn, ∀ T : ℕ, ∀ j : ℕ, ∀ i : Fin (p j).1,
      shiftedPoissonOffer j ((p j).2 i)∈physicalRepairWindow n Finset.univ η T ↔
      shiftedPoissonOffer j ((p j).2 i)∈physicalRepairAcceptWindow n η ∧
        ((p j).2 i).1<physicalLateTime η T := by
  filter_upwards [unbounded_poisson_no_deterministic_clocks hn (fun T => physicalLateTime η T)] with p hp
  intro T j i
  rw [physicalRepairWindow_eq_inclusive (by omega : 0<n) hη]
  exact and_congr_right (fun _ => ⟨fun H => lt_of_le_of_ne H (hp T j i),le_of_lt⟩)

theorem physicalRepairWindow_causal_cap {n : ℕ} (hn : 0<n) {η T : ℝ} (hη : 0<η)
    (hη1 : η≤1) (hT : 0<T) :
    physicalRepairWindow n Finset.univ η T ⊆
      physicalBoundedPrice n (repairPastCap n (physicalLateTime η T)) := by
  intro z hz
  have HH := (physicalRepairWindow_eq_inclusive hn hη z).mp hz
  have ht : physicalLateTime η T<1 := physicalLateTime_lt_one hη T
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have H : 4/((n:ℝ)*(1-z.1)) ≤ 4/((n:ℝ)*(1-physicalLateTime η T)) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos hn' (sub_pos.mpr ht))
      (mul_le_mul_of_nonneg_left (by linarith only [HH.2]) hn'.le)
  have Hcap : (4:ℝ)/((n:ℝ)*(1-physicalLateTime η T)) ≤ repairPastCap n (physicalLateTime η T) := by
    refine (Nat.le_ceil _).trans ?_
    simp [repairPastCap]
  exact ⟨⟨by linarith only [hη1,HH.1.1],HH.1.2.1.le⟩,
    Set.mem_univ _,HH.1.2.2.1,(HH.1.2.2.2.trans H).trans Hcap⟩

theorem physical_repair_window_causal_cap_law {n : ℕ} (hn : 2≤n)
    {η T : ℝ} (hη : 0<η) (hη1 : η≤1) (hT : 0<T)
    (d : ℕ) (U : Fin d→Set (CheapPhysicalOffer n)) (hU : ∀ j,MeasurableSet (U j)) :
    let C : Finset (CompleteEdge n) := Finset.univ
    let N := repairPastCap n (physicalLateTime η T)
    (poissonRectangleLaw ((4/(n:ℝ)*C.card*T).toNNReal)
        ((janossyTimeUniform T).prod (repairWindowMarkLaw C))).map
          (fun p j => poissonTapeCount (U j) p) =
      (unboundedPoissonTapeLaw n hn).map
        (fun p j => ∑ i : Fin N, poissonTapeCount
          ((shiftedPoissonOffer i.val ⁻¹' physicalRepairWindow n C η T) ∩
            ((clockFirstPhysicalLog n η ∘ shiftedPoissonOffer i.val) ⁻¹' U j)) (p i.val)) := by
  let C : Finset (CompleteEdge n) := Finset.univ
  have hn0 : 0<n := by omega
  letI : Nonempty (CompleteEdge n) := Fintype.card_pos_iff.mp (completeEdge_card_pos hn)
  have hC : C.Nonempty := Finset.univ_nonempty
  have hN := physicalRepairWindow_causal_cap hn0 hη hη1 hT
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


theorem physicalRepair_native_count_eq_horizon {n : ℕ} (hn : 2≤n) {η : ℝ} (hη : 0<η)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code) :
    ∀ᵐ p ∂unboundedPoissonTapeLaw n hn, ∀ T : ℕ,
      physicalRepairCountCode Finset.univ η T (repairPastCap n (physicalLateTime η T)) code p =
      physicalRepairCausalCounts η code hc (physicalLateTime η T)
        (poissonStrictPastCounts (physicalLateTime η T) p) := by
  filter_upwards [physicalRepairWindow_actual_strict_horizons_ae hn hη] with p hp
  intro T
  funext a
  rw [physicalRepairCausalCounts_exact]
  unfold physicalRepairCountCode
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i hi
  unfold poissonTapeCount
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Set.mem_inter_iff,Set.mem_preimage]
  rw [hp T i.val j]
  tauto

theorem physical_decoded_horizon_matches_canonical_fixed {n : ℕ} (hn : 2≤n)
    {η T : ℝ} (hη : 0<η) (hη1 : η≤1) (hT : 0<T)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hcode : Measurable code)
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)) (hD : Measurable D) :
    letI : IsProbabilityMeasure ((allOfferedRepairMarks n).map Prod.snd) := by
      rw [actual_repair_raw_mark_projection]
      letI : Nonempty (CompleteEdge n) := Fintype.card_pos_iff.mp (completeEdge_card_pos hn)
      exact repairWindow_mark_probability _ Finset.univ_nonempty
    (unboundedPoissonTapeLaw n hn).map
           (D ∘ physicalRepairCountCode Finset.univ η T (repairPastCap n (physicalLateTime η T)) code) =
        ((rawGapTapeLaw (allRawRepairRate n) (allRawRepairRate_pos hn)).prod
          (Measure.infinitePi fun _ : ℕ => (allOfferedRepairMarks n).map Prod.snd)).map
          (D ∘ tapeCountCode code ∘ rawHorizonReadout T) := by
  letI : Nonempty (CompleteEdge n) := Fintype.card_pos_iff.mp (completeEdge_card_pos hn)
  let C : Finset (CompleteEdge n) := Finset.univ
  let N := repairPastCap n (physicalLateTime η T)
  let μ := poissonRectangleLaw ((4/(n:ℝ)*C.card*T).toNNReal)
    ((janossyTimeUniform T).prod (repairWindowMarkLaw C))
  haveI := janossyTimeUniform_probability hT
  haveI := repairWindow_mark_probability C (Finset.univ_nonempty)
  haveI : IsProbabilityMeasure μ := poissonRectangleLaw_probability _ _
  have HP := measure_map_count_code_from_finite_queries μ (unboundedPoissonTapeLaw n hn)
    (tapeCountCode code) (physicalRepairCountCode C η T N code)
    (tapeCountCode_measurable hcode) (physicalRepairCountCode_measurable C η T N hcode)
    (fun d u => physical_repair_window_causal_cap_law hn hη hη1 hT d (fun i => finiteBoolQuerySet code (u i))
      (fun i => finiteBoolQuerySet_measurable hcode (u i)))
  have H := congrArg (fun Q => Q.map D) HP.symm
  dsimp only at H
  rw [Measure.map_map hD (physicalRepairCountCode_measurable C η T N hcode),
    Measure.map_map hD (tapeCountCode_measurable hcode)] at H
  let ν := (allOfferedRepairMarks n).map Prod.snd
  have hν : ν = repairWindowMarkLaw C := actual_repair_raw_mark_projection n
  letI : IsProbabilityMeasure ν := by
    rw [hν]
    exact repairWindow_mark_probability C Finset.univ_nonempty
  refine H.trans ?_
  let r := allRawRepairRate n
  have hr : 0<r := allRawRepairRate_pos hn
  have hrate : 4/(n:ℝ)*C.card*T = r*T := by simp [C,r,allRawRepairRate]
  have Eν := congrArg (fun Q => (poissonRectangleLaw ((r*T).toNNReal)
    ((janossyTimeUniform T).prod Q)).map (D ∘ tapeCountCode code)) hν
  dsimp only at Eν
  unfold μ
  rw [hrate,← Eν]
  symm
  apply Measure.ext
  intro S hS
  let f : PoissonRectangleSample (CheapPhysicalOffer n) → ℝ≥0∞ :=
    S.indicator (fun _ => 1) ∘ D ∘ tapeCountCode code
  have hf : Measurable f := ((measurable_const (a:=(1:ℝ≥0∞))).indicator hS).comp
    (hD.comp (tapeCountCode_measurable hcode))
  have hsym m (σ : Equiv.Perm (Fin m)) p : f ⟨m,p ∘ σ⟩ = f ⟨m,p⟩ := by
    have HC : tapeCountCode code (⟨m,p ∘ σ⟩ : PoissonRectangleSample (CheapPhysicalOffer n)) =
        tapeCountCode code ⟨m,p⟩ := funext fun q => poissonTapeCount_perm _ p σ
    exact congrArg (S.indicator (fun _ => (1:ℝ≥0∞)) ∘ D) HC
  have E := raw_cumulative_horizon_matches_finite_PPP ν hr hT f hf hsym
  let g := D ∘ tapeCountCode code
  have hg : Measurable g := hD.comp (tapeCountCode_measurable hcode)
  rw [Measure.map_apply (hD.comp ((tapeCountCode_measurable hcode).comp (rawHorizonReadout_measurable hT.le))) hS,
    Measure.map_apply hg hS]
  change (∫⁻ p, ((g ∘ rawHorizonReadout T) ⁻¹' S).indicator 1 p ∂_) =
    (∫⁻ p, (g ⁻¹' S).indicator 1 p ∂_) at E
  rw [lintegral_indicator_one (hS.preimage (hg.comp (rawHorizonReadout_measurable hT.le))),
    lintegral_indicator_one (hS.preimage hg)] at E
  exact E


#print axioms physical_decoded_horizon_matches_canonical_fixed
#print axioms physical_repair_window_causal_cap_law
#print axioms physicalRepair_native_count_eq_horizon
#print axioms physicalRepairWindow_actual_strict_horizons_ae
end AABFluid
