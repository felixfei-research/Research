import AABPoissonReplayStabilizes
import AABPoissonFixedCut
open MeasureTheory ProbabilityTheory Set Filter Finset Function OnlineTreeControl SimpleGraph AABRepair
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 900000
local instance {n : ℕ} : MeasurableSpace (CompleteEdge n) := ⊤
local instance {n : ℕ} : MeasurableSingletonClass (CompleteEdge n) :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

def lateRepairCountFromHistory {n : ℕ} (η T : ℝ)
    (N : ℕ) (code : CheapPhysicalOffer n→ℕ→Bool) (hc : Measurable code)
    (hist : PoissonHistoryQuery n→ℕ) (a : FiniteBoolQuery) : ℕ :=
  ∑ i : Fin N, hist ⟨i.val,⟨
    (shiftedPoissonOffer i.val ⁻¹' physicalRepairWindow n Finset.univ η T) ∩
      ((clockFirstPhysicalLog n η ∘ shiftedPoissonOffer i.val) ⁻¹' finiteBoolQuerySet code a),
    ((shiftedOffer_measurable i.val) (physicalRepairWindow_meas n Finset.univ η T)).inter
      (((clockFirstPhysicalLog_measurable n η).comp (shiftedOffer_measurable i.val))
        (finiteBoolQuerySet_measurable hc a))⟩⟩

theorem lateRepairCountFromHistory_measurable {n : ℕ} (η T : ℝ) (N : ℕ)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code) :
    Measurable (lateRepairCountFromHistory η T N code hc) :=
  measurable_pi_lambda _ fun a => Finset.measurable_sum _ fun i _ => measurable_pi_apply _

theorem physicalRepairWindow_after_cut {n : ℕ} {η T : ℝ} (hη : 0<η)
    {z : CheapPhysicalOffer n} (hz : z∈physicalRepairWindow n Finset.univ η T) :
    1-η < z.1 := by
  have h1 : z.1<1 := hz.2
  have hx : 0 < Real.log (η/(1-z.1)) := hz.1.1.1
  have H := Real.exp_lt_exp.mpr hx
  rw [Real.exp_zero,Real.exp_log (div_pos hη (sub_pos.mpr h1))] at H
  have HH := (lt_div_iff₀ (sub_pos.mpr h1)).mp H
  linarith

theorem lateRepairCountFromHistory_exact {n : ℕ} {η T : ℝ} (hη : 0<η) (N : ℕ)
    {code : CheapPhysicalOffer n→ℕ→Bool} (hc : Measurable code) (p : UnboundedPoissonTape n) :
    lateRepairCountFromHistory η T N code hc (poissonTimeSplitCounts (1-η) 1 p) =
       physicalRepairCountCode Finset.univ η T N code p := by
  funext a
  unfold lateRepairCountFromHistory physicalRepairCountCode poissonTimeSplitCounts
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext z
  change (_ ∧ _) ∧ 1-η ≤ z.1 ↔ _
  refine ⟨And.left,fun hz => ⟨hz,?_⟩⟩
  exact (physicalRepairWindow_after_cut hη hz.1).le

theorem physical_raw_horizon_product_early {n : ℕ} (hn : 2≤n)
    {η T : ℝ} (hη : 0<η) (hη1 : η<1) (hT : 0<T) :
    letI : IsProbabilityMeasure ((allOfferedRepairMarks n).map Prod.snd) := by
      rw [actual_repair_raw_mark_projection]
      letI : Nonempty (CompleteEdge n) := Fintype.card_pos_iff.mp (completeEdge_card_pos hn)
      exact repairWindow_mark_probability _ Finset.univ_nonempty
    ∃ (N : ℕ) (code : CheapPhysicalOffer n→ℕ→Bool)
      (D : (FiniteBoolQuery→ℕ) → PoissonRectangleSample (CheapPhysicalOffer n)),
      Measurable code ∧ Injective code ∧ Measurable D ∧
      (∀ s : PoissonRectangleSample (CheapPhysicalOffer n), Injective (Prod.fst ∘ s.2) →
         D (tapeCountCode code s) = ⟨s.1,s.2 ∘ Tuple.sort (Prod.fst ∘ s.2)⟩) ∧
      (unboundedPoissonTapeLaw n hn).map (fun p =>
         (poissonStrictPastCounts (1-η) p,D (physicalRepairCountCode Finset.univ η T N code p))) =
        ((unboundedPoissonTapeLaw n hn).map (poissonStrictPastCounts (1-η))).prod
        (((rawGapTapeLaw (allRawRepairRate n) (allRawRepairRate_pos hn)).prod
          (Measure.infinitePi fun _ : ℕ => (allOfferedRepairMarks n).map Prod.snd)).map
          (D ∘ tapeCountCode code ∘ rawHorizonReadout T)) := by
  obtain ⟨N,code,D,hc,hi,hd,hs,H⟩ := physical_decoded_horizon_matches_canonical hn hη hη1.le hT
  refine ⟨N,code,D,hc,hi,hd,hs,?_⟩
  let P := unboundedPoissonTapeLaw n hn
  letI : IsProbabilityMeasure P := unboundedPoissonTapeLaw_probability hn
  have hI := unbounded_poisson_fixed_cut_configurations hn (t:=1-η) (by linarith) (by linarith)
  have hG : IndepFun (poissonStrictPastCounts (n:=n) (1-η))
      (D ∘ physicalRepairCountCode Finset.univ η T N code) P := by
    have J := hI.comp measurable_id (hd.comp (lateRepairCountFromHistory_measurable η T N hc))
    have E : (D ∘ lateRepairCountFromHistory η T N code hc) ∘ poissonTimeSplitCounts (1-η) 1 =
      D ∘ physicalRepairCountCode Finset.univ η T N code :=
      funext fun p => congrArg D (lateRepairCountFromHistory_exact hη N hc p)
    rwa [E] at J
  have H' := (indepFun_iff_map_prod_eq_prod_map_map
    (poissonStrictPastCounts_measurable (1-η)).aemeasurable
    (hd.comp (physicalRepairCountCode_measurable Finset.univ η T N hc)).aemeasurable).mp hG
  exact H'.trans (congrArg (fun Q => (P.map (poissonStrictPastCounts (1-η))).prod Q) H)

#print axioms physical_raw_horizon_product_early
end AABFluid
