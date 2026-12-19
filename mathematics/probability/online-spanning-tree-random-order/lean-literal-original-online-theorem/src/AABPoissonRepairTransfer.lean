import AABPoissonPhysicalReplayExact
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 950000

/-- Transfer the event of finite completion and the mean of the limiting paid sum
from a canonical monotone exhaustion, using only equality of each horizon law. -/
theorem repair_exhaustion_completion_and_cost_transfer
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    (F : ℕ→X→Z) (G : ℕ→Y→Z) (hF : ∀ k,Measurable (F k)) (hG : ∀ k,Measurable (G k))
    (law : ∀ k,P.map (F k)=Q.map (G k))
    (S : Set Z) (hS : MeasurableSet S)
    (hfin : ∀ᵐ y ∂Q, ∀ᶠ k in atTop,G k y∈S)
    (c : Z→ℝ≥0∞) (hc : Measurable c) (B : Y→ℝ≥0∞)
    (hB : ∀ k, ∀ᵐ y ∂Q,c (G k y)≤B y)
    (hM : ∀ᵐ x ∂P, Monotone (fun k => c (F k x))) :
    (∀ᵐ x ∂P,∃ k,F k x∈S) ∧
      (∫⁻ x,⨆ k,c (F k x) ∂P) ≤ ∫⁻ y,B y ∂Q := by
  let U (k : ℕ) := F k ⁻¹' S
  let V (k : ℕ) := G k ⁻¹' S
  have hU (k : ℕ) : P (U k)=Q (V k) := by
    simpa only [U,V,Measure.map_apply (hF k) hS,Measure.map_apply (hG k) hS] using
      congrArg (fun M : Measure Z => M S) (law k)
  let C (k : ℕ) : Set Y := ⋂ m ≥ k,V m
  have hcM : Monotone C := fun i j hij y hy =>
    Set.mem_iInter.mpr fun m => Set.mem_iInter.mpr fun hm =>
      Set.mem_iInter.mp (Set.mem_iInter.mp hy m) (hij.trans hm)
  have hCU : ∀ᵐ y ∂Q,y∈⋃ k,C k := hfin.mono fun y hy => by
    obtain ⟨k,H⟩ := eventually_atTop.mp hy
    exact Set.mem_iUnion.mpr ⟨k,Set.mem_iInter.mpr fun j => Set.mem_iInter.mpr (H j)⟩
  have hmC : MeasurableSet (⋃ k,C k) :=
    MeasurableSet.iUnion fun k => MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => hS.preimage (hG m)
  have full : Q (⋃ k,C k)=1 := (mem_ae_iff_prob_eq_one hmC).mp hCU
  have bound : 1≤P (⋃ k,U k) := by
    rw [← full,hcM.measure_iUnion]
    refine iSup_le fun k => ?_
    have H : C k ⊆ V k := (Set.iInter_subset _ k).trans (Set.iInter_subset _ le_rfl)
    calc
      Q (C k) ≤ Q (V k) := measure_mono H
      _ = P (U k) := (hU k).symm
      _ ≤ _ := measure_mono (Set.subset_iUnion _ k)
  have hUf : ∀ᵐ x ∂P,x∈⋃ k,U k :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion fun k => hS.preimage (hF k))).mpr
      (le_antisymm prob_le_one bound)
  refine ⟨hUf.mono (fun x hx => Set.mem_iUnion.mp hx),?_⟩
  change (∫⁻ x, ⨆ k, (c ∘ F k) x ∂P) ≤ ∫⁻ y,B y ∂Q
  rw [lintegral_iSup' (fun k => (hc.comp (hF k)).aemeasurable) hM]
  refine iSup_le fun k => ?_
  calc
    _ = ∫⁻ z,c z ∂P.map (F k) := (lintegral_map hc (hF k)).symm
    _ = ∫⁻ z,c z ∂Q.map (G k) := by rw [law k]
    _ = ∫⁻ y,c (G k y) ∂Q := lintegral_map hc (hG k)
    _ ≤ _ := lintegral_mono_ae (hB k)

local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (SimpleGraph (Fin n)) := ⊤

theorem physical_native_paid_exhaustion_monotone {n : ℕ} (hn : 2≤n) {η : ℝ} (hη : 0<η)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n))
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s)
    (G : (PoissonHistoryQuery n→ℕ) → SimpleGraph (Fin n)) :
    ∀ᵐ p ∂unboundedPoissonTapeLaw n hn, Monotone (fun T : ℕ =>
      ENNReal.ofReal (normalizedHorizonOutcome η
        (G (poissonStrictPastCounts (1-η) p),D (physicalRepairCausalCounts η code hc
          (physicalLateTime η (T+1)) (poissonStrictPastCounts (physicalLateTime η (T+1)) p)))).2) := by
  filter_upwards [unbounded_poisson_global_clock_distinct hn,unboundedPoissonTape_shifted_support hn] with p hclock hs
  have hp (j : ℕ) (i : Fin (p j).1) : 0≤((p j).2 i).2.2 := by
    have H := (hs j i).2.1
    change (j:ℝ)<(j:ℝ)+((p j).2 i).2.2 at H
    linarith
  have h0 : 0<n := by omega
  intro s t hst
  dsimp only
  rw [physical_native_outcome_eq_actual_replay h0 hη (physicalLateTime_lt_one hη (s+1)) p hp hclock hc D hD,
    physical_native_outcome_eq_actual_replay h0 hη (physicalLateTime_lt_one hη (t+1)) p hp hclock hc D hD]
  exact ENNReal.ofReal_le_ofReal (actual_physical_repair_replay_monotone h0 hη _ p hp
    (by exact_mod_cast (Nat.add_le_add_right hst 1)))

theorem canonical_actual_repair_horizons_eventually_tree {n : ℕ} (hn : 2≤n)
    (G : SimpleGraph (Fin n)) (hG : G.IsAcyclic)
    {code : CheapPhysicalOffer n→ℕ→Bool}
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n))
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s) (η : ℝ) :
    ∀ᵐ p ∂canonicalRawRepairLaw hn, ∀ᶠ T : ℕ in atTop,
      (normalizedHorizonOutcome η (G,D (tapeCountCode code
        (rawHorizonReadout ((T+1:ℕ):ℝ) (fun i => (p i).1,fun i => (p i).2.2))))).1.IsTree := by
  have h0 : 0<n := by omega
  letI : Nonempty (Fin n) := ⟨⟨0,h0⟩⟩
  letI : Nonempty G.ConnectedComponent := ⟨G.connectedComponentMk ⟨0,h0⟩⟩
  have hb : 0<components G := Nat.card_pos
  let b := components G-1
  have hB : components G=b+1 := by dsimp [b]; omega
  let ρ := allOfferedRepairMarks n
  letI : IsProbabilityMeasure ρ := allOfferedRepairMarks_probability hn
  let r := allRawRepairRate n
  have hr : 0<r := allRawRepairRate_pos hn
  letI := isProbabilityMeasure_expMeasure hr
  let μ := canonicalRawRepairLaw hn
  have hE : ∀ᵐ p ∂μ, stoppedRepairSuccessful b G p :=
    stoppedRepair_success_ae h0 ρ (fun _ h => canonical_cross_positive hn h) hr b G hB hG
  have hF : ∀ᵐ p ∂μ, (stoppedRepairFinalGraph b G p).IsTree :=
    stoppedRepairFinal_actual_tree h0 ρ (fun _ h => canonical_cross_positive hn h) hr b G hB hG
  have hP : ∀ᵐ p ∂μ,∀ j,0<(p j).1 := by
    apply ae_all_iff.mpr
    intro j
    have H : ∀ᵐ p ∂(expMeasure r).prod ρ,0<p.1 :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).mpr
        ((expMeasure_pos_gap r).mono fun x hx => ae_of_all _ fun _ => hx)
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (expMeasure r).prod ρ) j).quasiMeasurePreserving.ae H
  have hN : ∀ᵐ p ∂μ,∀ T : ℕ,0<T→∃ m,(fun i => (p i).1)∈rawHorizonSlice T m := by
    apply ae_all_iff.mpr
    intro T
    by_cases hT : 0<T
    · have H := rawHorizonSlice_exists_ae hr (T:=(T:ℝ)) (by exact_mod_cast hT)
      let R := fun p : RawRepairTape n => ((fun i => (p i).1),(fun i => (p i).2))
      have hR : Measurable R :=
        (measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
        (measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i))
      have hMap : μ.map (fun p i => (p i).1) = rawGapTapeLaw r hr := by
        change μ.map (Prod.fst ∘ R) = _
        rw [← Measure.map_map measurable_fst hR]
        change ((rawMarkedRepairTapeLaw r hr ρ).map (fun p => ((fun i => (p i).1),(fun i => (p i).2)))).map
          Prod.fst = _
        rw [rawMarkedRepairTape_unzip r hr ρ,Measure.map_fst_prod,measure_univ,one_smul]
      exact ((MeasurePreserving.mk hR.fst hMap).quasiMeasurePreserving.ae H).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => (hT h).elim
  filter_upwards [hE,hF,hP,hN] with p he hf hp hN
  have H := actual_raw_repair_horizon_eventually_exact b G p he (fun j => (hp j).le) hN
  obtain ⟨L,hL⟩ := eventually_atTop.mp H
  apply eventually_atTop.mpr
  refine ⟨L,fun T hT => ?_⟩
  obtain ⟨m,hm⟩ := hN (T+1) (by omega)
  have heq := canonical_horizon_decoder_exact (by positivity : (0:ℝ)≤((T+1:ℕ):ℝ))
    ((fun i => (p i).1),(fun i => (p i).2.2)) hm D hD
  have H' := hL (T+1) (by omega)
  rw [heq,normalizedHorizonOutcome]
  dsimp only
  rw [H']
  exact hf

def rawRepairProject {n : ℕ} (p : RawRepairTape n) :=
  ((fun i => (p i).1),(fun i => (p i).2.2))

theorem canonicalRawRepairLaw_project {n : ℕ} (hn : 2≤n) :
    letI : IsProbabilityMeasure ((allOfferedRepairMarks n).map Prod.snd) := by
      rw [actual_repair_raw_mark_projection]
      letI : Nonempty (CompleteEdge n) := Fintype.card_pos_iff.mp (completeEdge_card_pos hn)
      exact repairWindow_mark_probability _ Finset.univ_nonempty
    (canonicalRawRepairLaw hn).map rawRepairProject =
      (rawGapTapeLaw (allRawRepairRate n) (allRawRepairRate_pos hn)).prod
        (Measure.infinitePi fun _ : ℕ => (allOfferedRepairMarks n).map Prod.snd) := by
  let ρ := allOfferedRepairMarks n
  letI : IsProbabilityMeasure ρ := allOfferedRepairMarks_probability hn
  let r := allRawRepairRate n
  have hr : 0<r := allRawRepairRate_pos hn
  letI := isProbabilityMeasure_expMeasure hr
  letI : IsProbabilityMeasure (rawGapTapeLaw r hr) := by
    unfold rawGapTapeLaw
    infer_instance
  let f (p : RawRepairTape n) := ((fun i => (p i).1),(fun i => (p i).2))
  let g (p : (ℕ→ℝ) × (ℕ→CheapPhysicalOffer n)) := (p.1,fun i => (p.2 i).2)
  have hf : Measurable f :=
    (measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
      (measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i))
  have hQ : Measurable (fun p : ℕ→CheapPhysicalOffer n => fun i => (p i).2) :=
    measurable_pi_lambda _ fun i => measurable_snd.comp (measurable_pi_apply i)
  have hg : Measurable g := measurable_fst.prodMk (hQ.comp measurable_snd)
  change (rawMarkedRepairTapeLaw r hr ρ).map (g ∘ f) = _
  rw [← Measure.map_map hg hf]
  change ((rawMarkedRepairTapeLaw r hr ρ).map (fun p => ((fun i => (p i).1),(fun i => (p i).2)))).map g = _
  rw [rawMarkedRepairTape_unzip r hr ρ]
  change ((rawGapTapeLaw r hr).prod (Measure.infinitePi fun _ : ℕ => ρ)).map
    (Prod.map id (fun p i => (p i).2)) = _
  rw [← Measure.map_prod_map _ _ measurable_id hQ,Measure.map_id,
    Measure.infinitePi_map_pi _ (fun _ => measurable_snd)]

#print axioms canonicalRawRepairLaw_project
#print axioms physical_native_paid_exhaustion_monotone
#print axioms canonical_actual_repair_horizons_eventually_tree
#print axioms repair_exhaustion_completion_and_cost_transfer
end AABFluid
