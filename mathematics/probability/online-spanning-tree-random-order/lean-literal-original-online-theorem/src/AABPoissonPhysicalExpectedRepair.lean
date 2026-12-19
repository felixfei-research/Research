import AABPoissonPhysicalCompletes
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1000000
attribute [local irreducible] stoppedRepairCost canonicalRepairObservedOutcome
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (SimpleGraph (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem canonicalRawRepairLaw_prices_nonnegative {n : ℕ} (hn : 2≤n) :
    ∀ᵐ p ∂canonicalRawRepairLaw hn,∀ i,(0:ℝ)≤(p i).2.2.2 := by
  let ρ := allOfferedRepairMarks n
  letI : IsProbabilityMeasure ρ := allOfferedRepairMarks_probability hn
  let r := allRawRepairRate n
  have hr : 0<r := allRawRepairRate_pos hn
  letI := isProbabilityMeasure_expMeasure hr
  let Q := canonicalRawRepairLaw hn
  letI : Nonempty (CompleteEdge n) := Fintype.card_pos_iff.mp (completeEdge_card_pos hn)
  have ht : ∀ᵐ x ∂ρ,0≤x.2.2 := by
    have H : ∀ᵐ v ∂ρ.map Prod.snd,(0:ℝ)≤v.2 := by
      rw [actual_repair_raw_mark_projection,repairWindowMarkLaw]
      haveI := repairWindow_mark_probability (n:=n) Finset.univ Finset.univ_nonempty
      apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_snd)).mpr
      exact ae_of_all _ fun _ =>
        (ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioc (a:=0) (b:=1))).mono
          fun _ h => h.1.le
    exact (ae_map_iff measurable_snd.aemeasurable (measurableSet_le measurable_const measurable_snd)).mp H
  apply ae_all_iff.mpr
  intro i
  have H : ∀ᵐ x ∂(expMeasure r).prod ρ,0≤x.2.2.2 :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const
      (measurable_snd.comp (measurable_snd.comp measurable_snd)))).mpr (ae_of_all _ fun _ => ht)
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (expMeasure r).prod ρ) i).quasiMeasurePreserving.ae H

theorem canonicalRepairObservedOutcome_expected_dominated {n : ℕ} (hn : 2≤n)
    {η : ℝ} (hη : 0<η) (G : SimpleGraph (Fin n)) (hG : G.IsAcyclic)
    {code : CheapPhysicalOffer n→ℕ→Bool}
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n))
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s) (T : ℕ) (hT : 0<T) :
    ∀ᵐ p ∂canonicalRawRepairLaw hn,
      ENNReal.ofReal (canonicalRepairObservedOutcome η code D T (G,p)).2 ≤
        ENNReal.ofReal (stoppedRepairCost (components G-1) G p / η) := by
  have hn0 : 0<n := by omega
  letI : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨0,hn0⟩⟩
  have hb : 0<components G := Nat.card_pos
  let b := components G-1
  have hB : components G=b+1 := by dsimp [b]; omega
  let ρ := allOfferedRepairMarks n
  letI : IsProbabilityMeasure ρ := allOfferedRepairMarks_probability hn
  let r := allRawRepairRate n
  have hr : 0<r := allRawRepairRate_pos hn
  letI := isProbabilityMeasure_expMeasure hr
  have he : ∀ᵐ p ∂canonicalRawRepairLaw hn, stoppedRepairSuccessful b G p :=
    stoppedRepair_success_ae hn0 ρ (fun _ h => canonical_cross_positive hn h) hr b G hB hG
  have hT' : (0:ℝ)<T := by exact_mod_cast hT
  have hQ : ∀ᵐ p ∂canonicalRawRepairLaw hn,∃ m,(fun i => (p i).1) ∈ rawHorizonSlice T m := by
    have H := rawHorizonSlice_exists_ae hr hT'
    let R := fun p : RawRepairTape n => ((fun i => (p i).1),(fun i => (p i).2))
    have hR : Measurable R :=
      (measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i))
    have M : (canonicalRawRepairLaw hn).map (fun p i => (p i).1) = rawGapTapeLaw r hr := by
      change (rawMarkedRepairTapeLaw r hr ρ).map (Prod.fst ∘ R) = _
      rw [← Measure.map_map measurable_fst hR]
      change ((rawMarkedRepairTapeLaw r hr ρ).map (fun p => ((fun i => (p i).1),(fun i => (p i).2)))).map
        Prod.fst = _
      rw [rawMarkedRepairTape_unzip r hr ρ,Measure.map_fst_prod,measure_univ,one_smul]
    exact (MeasurePreserving.mk hR.fst M).quasiMeasurePreserving.ae H
  filter_upwards [he,hQ,canonicalRawRepairLaw_prices_nonnegative hn] with p he hQ hp
  obtain ⟨m,hm⟩ := hQ
  have hh := canonical_horizon_decoder_exact hT'.le (rawRepairProject p) hm D hD
  unfold canonicalRepairObservedOutcome normalizedHorizonOutcome
  rw [hh]
  dsimp only
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ hη.le
  have heq : List.ofFn (rawHorizonReadout T (rawRepairProject p)).2 = rawAbsoluteRepairList p m := by
    let k := rawHorizonSize T (fun i => (p i).1)
    have hk : k=m := rawHorizonSize_of_mem hT'.le hm
    have E : List.ofFn (rawHorizonReadout T (rawRepairProject p)).2 = rawAbsoluteRepairList p k := by
      unfold rawHorizonReadout rawRepairProject rawAbsoluteRepairList
      congr 1
      funext i
      apply Prod.ext
      · change arrivalCumulative (arrivalPrefix k (fun i => (p i).1)) i =
          cumulativeRawPrefix (fun i => (p i).1) (i.val+1)
        unfold arrivalCumulative arrivalPrefix cumulativeRawPrefix
        simp only [Fin.le_iff_val_le_val]
        rw [Fin.sum_univ_eq_sum_range (fun j => if j ≤ i.val then (p j).1 else 0)]
        symm
        calc
          _ = ∑ j ∈ Finset.range (i.val+1), (if j ≤ i.val then (p j).1 else 0) := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
          _ = _ := Finset.sum_subset (Finset.range_mono i.isLt) (fun j _ hj => by
            have H : ¬ (j ≤ i.val) := by simpa [Finset.mem_range,Nat.lt_succ_iff] using hj
            simp [H])
      · rfl
    rwa [hk] at E
  rw [heq]
  exact actual_raw_finite_repair_cost_le_stopped b m G p he hp

theorem stoppedRepairCost_nonnegative {n : ℕ} (b : ℕ) (G : SimpleGraph (Fin n))
    (p : RawRepairTape n) (hp : ∀ i,0≤(p i).2.2.2) :
    0 ≤ stoppedRepairCost b G p := by
  induction b generalizing G p with
  | zero => rw [stoppedRepairCost]
  | succ b ih =>
    rw [stoppedRepairCost,completionReadout]
    exact mul_nonneg (Real.exp_nonneg _) (add_nonneg
      (mul_nonneg (by positivity) (hp _))
      (ih _ _ (fun i => hp (firstEligibleIndex G p + 1 + i))))

theorem canonicalStoppedRepair_lintegral_residual {n : ℕ} (hn : 2≤n)
    (G : SimpleGraph (Fin n)) {η : ℝ} (hη : 0<η) :
    (∫⁻ p, ENNReal.ofReal (stoppedRepairCost (components G-1) G p / η) ∂canonicalRawRepairLaw hn) ≤
      ENNReal.ofReal (4*((components G-1:ℕ):ℝ)/(n*η)) := by
  have h0 : 0<n := by omega
  letI : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨0,h0⟩⟩
  have hb : 0<components G := Nat.card_pos
  let b := components G-1
  have hB : components G=b+1 := by dsimp [b]; omega
  have hme := stoppedRepairCost_measurable b G
  have hint : Integrable (stoppedRepairCost b G) (canonicalRawRepairLaw hn) := by
    have HI := (poissonCompletionCostLaw_integral h0 b G hB).1
    rw [← canonicalStoppedCost_explicit_law hn b G hB] at HI
    exact (integrable_map_measure measurable_id.aestronglyMeasurable hme.aemeasurable).mp HI
  have hnn : ∀ᵐ p ∂canonicalRawRepairLaw hn, 0≤stoppedRepairCost b G p / η :=
    (canonicalRawRepairLaw_prices_nonnegative hn).mono fun p hp =>
      div_nonneg (stoppedRepairCost_nonnegative b G p hp) hη.le
  change (∫⁻ p, ENNReal.ofReal (stoppedRepairCost b G p / η) ∂canonicalRawRepairLaw hn) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.div_const η) hnn]
  exact ENNReal.ofReal_le_ofReal (canonicalStoppedRepair_physical_cost hn b G hB hη).2

theorem physical_repair_expected_residual {n : ℕ} (hn : 2≤n) {η : ℝ} (hη : 0<η) (hη1 : η<1)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    {D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)} (hd : Measurable D)
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s)
    {G : (PoissonHistoryQuery n→ℕ) → SimpleGraph (Fin n)} (hG : Measurable G)
    (hforest : ∀ᵐ p ∂unboundedPoissonTapeLaw n hn,(G (poissonStrictPastCounts (1-η) p)).IsAcyclic) :
    let P := unboundedPoissonTapeLaw n hn
    (∫⁻ p,⨆ k : ℕ, ENNReal.ofReal (physicalRepairObservedOutcome η code hc D G (k+1) p).2 ∂P) ≤
      ∫⁻ p,ENNReal.ofReal (4*((components (G (poissonStrictPastCounts (1-η) p))-1:ℕ):ℝ)/(n*η)) ∂P := by
  let P := unboundedPoissonTapeLaw n hn
  let E := P.map (G ∘ poissonStrictPastCounts (1-η))
  let Q := E.prod (canonicalRawRepairLaw hn)
  letI : IsProbabilityMeasure P := unboundedPoissonTapeLaw_probability hn
  letI : IsProbabilityMeasure E :=
    Measure.isProbabilityMeasure_map (hG.comp (poissonStrictPastCounts_measurable _)).aemeasurable
  letI : IsProbabilityMeasure (canonicalRawRepairLaw hn) := canonicalRawRepairLaw_probability hn
  letI : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let f (k : ℕ) := physicalRepairObservedOutcome η code hc D G (k+1)
  let g (k : ℕ) := canonicalRepairObservedOutcome η code D (k+1)
  let C (x : SimpleGraph (Fin n) × ℝ) := ENNReal.ofReal x.2
  let b (e : SimpleGraph (Fin n)) : ℝ≥0∞ :=
    ENNReal.ofReal (4*((components e-1:ℕ):ℝ)/(n*η))
  have hf (k : ℕ) : Measurable (f k) := physicalRepairObservedOutcome_measurable η hc hd hG _
  have hg (k : ℕ) : Measurable (g k) := canonicalRepairObservedOutcome_measurable η hc hd _
  have hC : Measurable C := measurable_snd.ennreal_ofReal
  have hB : Measurable b := measurable_of_finite _
  have hforestE : ∀ᵐ e ∂E,e.IsAcyclic :=
    (ae_map_iff (hG.comp (poissonStrictPastCounts_measurable _)).aemeasurable
      (MeasurableSpace.measurableSet_top (s:={e : SimpleGraph (Fin n) | e.IsAcyclic}))).mpr hforest
  have hMono : ∀ᵐ p ∂P,Monotone (fun k => (C ∘ f k) p) := by
    have H := physical_native_paid_exhaustion_monotone hn hη hc D hD G
    simpa only [C,f,Function.comp_apply,physicalRepairObservedOutcome,Nat.cast_add,Nat.cast_one] using H
  change (∫⁻ p, ⨆ k : ℕ,(C ∘ f k) p ∂P) ≤ ∫⁻ p,(b ∘ G ∘ poissonStrictPastCounts (1-η)) p ∂P
  rw [lintegral_iSup' (fun k => (hC.comp (hf k)).aemeasurable) hMono]
  change (⨆ k : ℕ, ∫⁻ p,(C ∘ f k) p ∂P) ≤ ∫⁻ p,b ((G ∘ poissonStrictPastCounts (1-η)) p) ∂P
  rw [← lintegral_map hB (hG.comp (poissonStrictPastCounts_measurable (1-η)))]
  apply iSup_le
  intro k
  calc
    _ = ∫⁻ x, C x ∂P.map (f k) := (lintegral_map hC (hf k)).symm
    _ = ∫⁻ x, C x ∂Q.map (g k) := by rw [observedRepairOutcome_map_eq hn hη hη1 hc hd hG (k+1) (by omega)]
    _ = ∫⁻ e, (∫⁻ p, (C ∘ g k) (e,p) ∂canonicalRawRepairLaw hn) ∂E := by
      rw [lintegral_map hC (hg k)]
      change (∫⁻ x, (C ∘ g k) x ∂E.prod (canonicalRawRepairLaw hn)) = _
      exact lintegral_prod _ (hC.comp (hg k)).aemeasurable
    _ ≤ ∫⁻ e,b e ∂E := lintegral_mono_ae (hforestE.mono fun e he =>
      (lintegral_mono_ae (canonicalRepairObservedOutcome_expected_dominated hn hη e he D hD
        (k+1) (by omega))).trans (canonicalStoppedRepair_lintegral_residual hn e hη))

#print axioms physical_repair_expected_residual
#print axioms canonicalRepairObservedOutcome_expected_dominated
end AABFluid
