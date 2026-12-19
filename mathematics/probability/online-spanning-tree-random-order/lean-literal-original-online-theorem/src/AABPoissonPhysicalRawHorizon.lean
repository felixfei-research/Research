import AABPoissonCumulativeHorizon
import AABPoissonGlobalRepairClock
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 850000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem actual_repair_raw_mark_projection (n : ℕ) :
    (allOfferedRepairMarks n).map Prod.snd = repairWindowMarkLaw
      (Finset.univ : Finset (CompleteEdge n)) := by
  unfold allOfferedRepairMarks repairWindowMarkLaw normPoissonMeasure
  rw [Finset.coe_univ,Measure.restrict_univ,← Finset.coe_univ,Measure.count_apply_finset,Finset.card_univ]
  rw [restrict_Ioc_eq_restrict_Icc (μ:=(volume : Measure ℝ)) (a:=0) (b:=1)]
  rw [Measure.prod_smul_left]
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply measurable_snd hS,Measure.smul_apply,Measure.smul_apply,
    Measure.finset_sum_apply,Measure.prod_apply hS,lintegral_count]
  simp only [smul_eq_mul]
  congr 1
  rw [tsum_fintype]
  apply Finset.sum_congr rfl
  intro e _
  rw [Measure.map_apply (repairMarkForEdge_measurable e) (measurable_snd hS)]
  rfl

/-- The exact actual physical count decoder has the same law as the decoder
applied to the canonical exponential-clock tape stopped at a deterministic horizon. -/
theorem physical_decoded_horizon_matches_canonical {n : ℕ} (hn : 2≤n)
    {η T : ℝ} (hη : 0<η) (hη1 : η≤1) (hT : 0<T) :
    letI : IsProbabilityMeasure ((allOfferedRepairMarks n).map Prod.snd) := by
      rw [actual_repair_raw_mark_projection]
      letI : Nonempty (CompleteEdge n) := Fintype.card_pos_iff.mp (completeEdge_card_pos hn)
      exact repairWindow_mark_probability _ Finset.univ_nonempty
    ∃ (N : ℕ) (code : CheapPhysicalOffer n→ℕ→Bool)
      (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)),
      Measurable code ∧ Injective code ∧ Measurable D ∧
      (∀ p : PoissonRectangleSample (CheapPhysicalOffer n), Injective (Prod.fst ∘ p.2) →
        D (tapeCountCode code p) = ⟨p.1,p.2 ∘ Tuple.sort (Prod.fst ∘ p.2)⟩) ∧
      (unboundedPoissonTapeLaw n hn).map
           (D ∘ physicalRepairCountCode Finset.univ η T N code) =
        ((rawGapTapeLaw (allRawRepairRate n) (allRawRepairRate_pos hn)).prod
          (Measure.infinitePi fun _ : ℕ => (allOfferedRepairMarks n).map Prod.snd)).map
          (D ∘ tapeCountCode code ∘ rawHorizonReadout T) := by
  letI : Nonempty (CompleteEdge n) := Fintype.card_pos_iff.mp (completeEdge_card_pos hn)
  let C : Finset (CompleteEdge n) := Finset.univ
  obtain ⟨N,code,D,hcode,hci,hD,hsort,H⟩ := physical_repair_count_reconstructed_law hn C
    Finset.univ_nonempty hη hη1 hT
  let ν := (allOfferedRepairMarks n).map Prod.snd
  have hν : ν = repairWindowMarkLaw C := actual_repair_raw_mark_projection n
  letI : IsProbabilityMeasure ν := by
    rw [hν]
    exact repairWindow_mark_probability C Finset.univ_nonempty
  refine ⟨N,code,D,hcode,hci,hD,hsort,H.trans ?_⟩
  let r := allRawRepairRate n
  have hr : 0<r := allRawRepairRate_pos hn
  have hrate : 4/(n:ℝ)*C.card*T = r*T := by simp [C,r,allRawRepairRate]
  have Eν := congrArg (fun Q => (poissonRectangleLaw ((r*T).toNNReal)
    ((janossyTimeUniform T).prod Q)).map (D ∘ tapeCountCode code)) hν
  dsimp only at Eν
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

#print axioms actual_repair_raw_mark_projection
#print axioms physical_decoded_horizon_matches_canonical
end AABFluid
