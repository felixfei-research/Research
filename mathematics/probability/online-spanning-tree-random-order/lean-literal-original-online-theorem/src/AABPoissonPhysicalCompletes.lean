import AABPoissonRepairTransfer
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1400000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩
local instance {n : ℕ} : MeasurableSpace (SimpleGraph (Fin n)) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (SimpleGraph (Fin n)) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def physicalRepairObservedOutcome {n : ℕ} (η : ℝ)
    (code : CheapPhysicalOffer n→ℕ→Bool) (hc : Measurable code)
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n))
    (G : (PoissonHistoryQuery n→ℕ) → SimpleGraph (Fin n)) (T : ℕ)
    (p : UnboundedPoissonTape n) :=
  normalizedHorizonOutcome η (G (poissonStrictPastCounts (1-η) p),
    D (physicalRepairCausalCounts η code hc (physicalLateTime η T)
      (poissonStrictPastCounts (physicalLateTime η T) p)))

def canonicalRepairObservedOutcome {n : ℕ} (η : ℝ)
    (code : CheapPhysicalOffer n→ℕ→Bool)
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n))
    (T : ℕ) (G : SimpleGraph (Fin n) × RawRepairTape n) :=
  normalizedHorizonOutcome η (G.1,D (tapeCountCode code (rawHorizonReadout T (rawRepairProject G.2))))

attribute [local irreducible] physicalRepairCausalCounts normalizedHorizonOutcome poissonStrictPastCounts

theorem physicalRepairObservedOutcome_measurable {n : ℕ} (η : ℝ)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    {D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)} (hD : Measurable D)
    {G : (PoissonHistoryQuery n→ℕ) → SimpleGraph (Fin n)} (hG : Measurable G) (T : ℕ) :
    Measurable (physicalRepairObservedOutcome η code hc D G T) := by
  let t := physicalLateTime η T
  have hm : Measurable (fun p : UnboundedPoissonTape n => (t,poissonStrictPastCounts t p)) :=
    measurable_const.prodMk (poissonStrictPastCounts_measurable t)
  have he : Measurable (fun p : UnboundedPoissonTape n =>
      physicalRepairCausalCounts η code hc t (poissonStrictPastCounts t p)) :=
    (physicalRepairCausalCounts_joint η hc).comp hm
  have Hleft : Measurable (fun p : UnboundedPoissonTape n => G (poissonStrictPastCounts (1-η) p)) :=
    hG.comp (poissonStrictPastCounts_measurable (1-η))
  have Hright : Measurable (fun p : UnboundedPoissonTape n =>
      D (physicalRepairCausalCounts η code hc t (poissonStrictPastCounts t p))) := hD.comp he
  unfold physicalRepairObservedOutcome
  exact (normalizedHorizonOutcome_measurable η).comp (Hleft.prodMk Hright)

theorem rawRepairProject_measurable {n : ℕ} : Measurable (rawRepairProject (n:=n)) :=
  (measurable_pi_lambda _ fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
    (measurable_pi_lambda _ fun i => (measurable_snd.comp measurable_snd).comp (measurable_pi_apply i))

theorem canonicalRepairObservedOutcome_measurable {n : ℕ} (η : ℝ)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    {D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)} (hD : Measurable D)
    (T : ℕ) : Measurable (canonicalRepairObservedOutcome η code D T) :=
  (normalizedHorizonOutcome_measurable η).comp (measurable_fst.prodMk
    (hD.comp ((tapeCountCode_measurable hc).comp
      ((rawHorizonReadout_measurable (by positivity : (0:ℝ)≤T)).comp
        (rawRepairProject_measurable.comp measurable_snd)))))

theorem observedRepairOutcome_map_eq {n : ℕ} (hn : 2≤n) {η : ℝ} (hη : 0<η) (hη1 : η<1)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    {D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)} (hD : Measurable D)
    {G : (PoissonHistoryQuery n→ℕ) → SimpleGraph (Fin n)} (hG : Measurable G)
    (T : ℕ) (hT : 0<T) :
    let P := unboundedPoissonTapeLaw n hn
    let E := P.map (G ∘ poissonStrictPastCounts (1-η))
    P.map (physicalRepairObservedOutcome η code hc D G T) =
      (E.prod (canonicalRawRepairLaw hn)).map (canonicalRepairObservedOutcome η code D T) := by
  let P := unboundedPoissonTapeLaw n hn
  let E := P.map (G ∘ poissonStrictPastCounts (1-η))
  letI : IsProbabilityMeasure P := unboundedPoissonTapeLaw_probability hn
  letI : IsProbabilityMeasure E :=
    Measure.isProbabilityMeasure_map (hG.comp (poissonStrictPastCounts_measurable _)).aemeasurable
  letI : IsProbabilityMeasure (canonicalRawRepairLaw hn) := canonicalRawRepairLaw_probability hn
  let F := D ∘ tapeCountCode code ∘ rawHorizonReadout (Y:=CompleteEdge n×ℝ) (T:ℝ)
  have hF : Measurable F := hD.comp ((tapeCountCode_measurable hc).comp
    (rawHorizonReadout_measurable (by positivity)))
  have HL := physical_combined_replay_finite_outcome_law hn hη hη1 T hT hc D hD G hG
  dsimp only at HL
  change P.map (physicalRepairObservedOutcome η code hc D G T) = _
  unfold physicalRepairObservedOutcome
  rw [HL,Measure.map_map hG (poissonStrictPastCounts_measurable (1-η)),
    ← canonicalRawRepairLaw_project hn,Measure.map_map hF rawRepairProject_measurable]
  change (E.prod ((canonicalRawRepairLaw hn).map (F ∘ rawRepairProject))).map _ = _
  rw [← Measure.map_id (μ:=E),Measure.map_prod_map _ _ measurable_id (hF.comp rawRepairProject_measurable),
    Measure.map_map (normalizedHorizonOutcome_measurable η)
      (measurable_id.prodMap (hF.comp rawRepairProject_measurable))]
  rfl

theorem actual_physical_repair_horizon_reaches_tree {n : ℕ} (hn : 2≤n) {η : ℝ} (hη : 0<η) (hη1 : η<1)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    {D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)} (hd : Measurable D)
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s)
    {G : (PoissonHistoryQuery n→ℕ) → SimpleGraph (Fin n)} (hG : Measurable G)
    (hforest : ∀ᵐ p ∂unboundedPoissonTapeLaw n hn,(G (poissonStrictPastCounts (1-η) p)).IsAcyclic) :
    ∀ᵐ p ∂unboundedPoissonTapeLaw n hn, ∃ T : ℕ,
      (physicalRepairObservedOutcome η code hc D G (T+1) p).1.IsTree := by
  let P := unboundedPoissonTapeLaw n hn
  let E := P.map (G ∘ poissonStrictPastCounts (1-η))
  let Q := E.prod (canonicalRawRepairLaw hn)
  letI : IsProbabilityMeasure P := unboundedPoissonTapeLaw_probability hn
  letI : IsProbabilityMeasure E :=
    Measure.isProbabilityMeasure_map (hG.comp (poissonStrictPastCounts_measurable _)).aemeasurable
  letI : IsProbabilityMeasure (canonicalRawRepairLaw hn) := canonicalRawRepairLaw_probability hn
  letI : IsProbabilityMeasure Q := by unfold Q; infer_instance
  let S : Set (SimpleGraph (Fin n) × ℝ) := {x | x.1.IsTree}
  have hS : MeasurableSet S := (MeasurableSpace.measurableSet_top (s:={x : SimpleGraph (Fin n) | x.IsTree})).preimage
    (measurable_fst : Measurable (Prod.fst : SimpleGraph (Fin n) × ℝ → SimpleGraph (Fin n)))
  let f (k : ℕ) := physicalRepairObservedOutcome η code hc D G (k+1)
  let g (k : ℕ) := canonicalRepairObservedOutcome η code D (k+1)
  have hf (k : ℕ) : Measurable (f k) := physicalRepairObservedOutcome_measurable η hc hd hG _
  have hg (k : ℕ) : Measurable (g k) := canonicalRepairObservedOutcome_measurable η hc hd _
  have hforestE : ∀ᵐ e ∂E,e.IsAcyclic :=
    (ae_map_iff (hG.comp (poissonStrictPastCounts_measurable _)).aemeasurable
      (MeasurableSpace.measurableSet_top (s:={e : SimpleGraph (Fin n) | e.IsAcyclic}))).mpr hforest
  have hGood : ∀ᵐ q ∂Q, ∀ᶠ k in atTop,g k q∈S := by
    have hM : MeasurableSet {q | ∀ᶠ k in atTop,g k q∈S} := by
      have E' : {q | ∀ᶠ k in atTop,g k q∈S} =
          ⋃ m : ℕ, ⋂ k ≥ m,(g k) ⁻¹' S := by ext q; simp [eventually_atTop]
      rw [E']
      exact MeasurableSet.iUnion fun m => MeasurableSet.iInter fun k =>
        MeasurableSet.iInter fun _ => hS.preimage (hg k)
    apply (Measure.ae_prod_iff_ae_ae hM).mpr
    exact hforestE.mono fun e he => canonical_actual_repair_horizons_eventually_tree hn e he D hD η
  exact (repair_exhaustion_completion_and_cost_transfer P Q f g hf hg
    (fun k => observedRepairOutcome_map_eq hn hη hη1 hc hd hG (k+1) (by omega))
    S hS hGood (fun _ => 0) measurable_const (fun _ => 0) (fun _ => ae_of_all _ fun _ => le_rfl)
      (ae_of_all _ fun _ => monotone_const)).1

theorem actual_combined_early_snapshot_is_forest_ae {n K : ℕ} (hn : 2≤n) (hK : 1≤K)
    (h M : ℝ) (A : PoissonVirtualRule n) {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n))
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s) :
    ∀ᵐ p ∂unboundedPoissonTapeLaw n hn,
      (decodedCheapGraph K h M A (D (earlyCheapHistoryCount h M code hc
        (poissonStrictPastCounts h p)))).IsAcyclic := by
  filter_upwards [unbounded_poisson_global_clock_distinct hn] with p hp
  rw [actual_combined_early_snapshot_eventwise h M h p hc D hD hp]
  let s := actualCheapPastTape h M h p
  let σ := Tuple.sort (Prod.fst ∘ s.2)
  have hJ : Injective (Prod.fst ∘ s.2) :=
    (actualCheapPastAtom_distinct hp).comp (Fintype.equivFin _).symm.injective
  have H : StrictMono (Prod.fst ∘ (s.2 ∘ σ)) :=
    (Tuple.monotone_sort (Prod.fst ∘ s.2)).strictMono_of_injective (hJ.comp σ.injective)
  have HE (i : Fin s.1) : (s.2 ∘ σ) i∈earlyCheapRegion n h M :=
    ((Fintype.equivFin (actualCheapPastIndex h M h p)).symm (σ i)).2.property.1
  exact (decodedCheapGraph_forest_and_residual hK h M A ⟨s.1,s.2 ∘ σ⟩ HE H).1

theorem actual_combined_poisson_late_horizon_reaches_tree {n K : ℕ} (hn : 2≤n) (hK : 1≤K)
    {η : ℝ} (hη : 0<η) (hη1 : η<1) (M : ℝ) (A : PoissonVirtualRule n)
    (hA : TapeMeasurablePoissonRule A) {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code)
    {D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)} (hd : Measurable D)
    (hD : ∀ s : PoissonRectangleSample (CheapPhysicalOffer n), StrictMono (Prod.fst ∘ s.2) →
      D (tapeCountCode code s)=s) :
    let G := decodedCheapGraph K (1-η) M A ∘ D ∘ earlyCheapHistoryCount (1-η) M code hc
    ∀ᵐ p ∂unboundedPoissonTapeLaw n hn, ∃ T : ℕ,
      (physicalRepairObservedOutcome η code hc D G (T+1) p).1.IsTree := by
  let G := decodedCheapGraph K (1-η) M A ∘ D ∘ earlyCheapHistoryCount (1-η) M code hc
  have hG : Measurable G := (decodedCheapGraph_measurable K (1-η) M A hA).comp
    (hd.comp (earlyCheapHistoryCount_measurable (1-η) M hc))
  exact actual_physical_repair_horizon_reaches_tree hn hη hη1 hc hd hD hG
    (actual_combined_early_snapshot_is_forest_ae hn hK (1-η) M A hc D hD)

#print axioms actual_combined_poisson_late_horizon_reaches_tree
#print axioms actual_physical_repair_horizon_reaches_tree
end AABFluid
