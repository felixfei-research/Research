import GinibreBulkDppActualLaw

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real
namespace GinibreWall
noncomputable section
open Classical
set_option maxHeartbeats 4800000

def bulkActualWindowCount (n : ℕ) (S : Set BulkWallXY) (x : BulkActualConfig n) : ℕ :=
  (Finset.univ.filter (fun i => x i ∈ S)).card

lemma measurable_bulkActualWindowCount (n : ℕ) (S : Set BulkWallXY) (hS : MeasurableSet S) :
    Measurable (bulkActualWindowCount n S) := by
  have he : bulkActualWindowCount n S = fun x =>
      ∑ i : Fin (n+1), ((fun x : BulkActualConfig n => x i) ⁻¹' S).indicator (fun _ => (1:ℕ)) x := by
    funext x
    simp [bulkActualWindowCount,Set.indicator]
  rw [he]
  exact Finset.measurable_fun_sum _ (fun i _ => measurable_const.indicator (measurable_pi_apply i hS))

def bulkSmallCountProbe (m : ℕ) : BoundedContinuousFunction BulkWallXY NNReal :=
  BoundedContinuousFunction.const _ (1/((m:NNReal)+1))

lemma bulkActualWindow_count_probe (n m : ℕ) (y a : ℝ) (S : Set BulkWallXY) (hS : MeasurableSet S) :
    (∫ c, stripWeakProbe (bulkSmallCountProbe m) c ∂(bulkActualDppLaw n y a S hS :
      Measure BulkWallCountState)) =
    ∫ x, Real.exp (-(1/(m+1:ℝ))*(bulkActualWindowCount n S x:ℝ)) ∂bulkDppChartProbability n y a := by
  change (∫ c, stripWeakProbe (bulkSmallCountProbe m) c ∂(bulkDppChartProbability n y a).map (bulkActualDppState n S)) = _
  rw [integral_map (f := fun c => stripWeakProbe (bulkSmallCountProbe m) c)
      (measurable_bulkActualDppState n S hS).aemeasurable
      (stripWeakProbe (bulkSmallCountProbe m)).continuous.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [bulkActualDppState,stripWeakProbe_filtered]
  congr 1
  simp only [bulkSmallCountProbe,BoundedContinuousFunction.const_apply,NNReal.coe_div,NNReal.coe_one,
    NNReal.coe_add,NNReal.coe_natCast,bulkActualWindowCount,Set.indicator,← Finset.sum_filter]
  simp [neg_mul,mul_comm]

lemma bulkReference_count_probe_tendsto_one (μ : ProbabilityMeasure BulkWallCountState) :
    Tendsto (fun m : ℕ => ∫ c, stripWeakProbe (bulkSmallCountProbe m) c ∂
      (μ : Measure BulkWallCountState)) atTop (𝓝 1) := by
  have ht : Tendsto (fun m : ℕ => 1/(m+1:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have H := tendsto_integral_of_dominated_convergence (μ := (μ : Measure BulkWallCountState)) (fun _ => (1:ℝ))
    (F := fun m c => stripWeakProbe (bulkSmallCountProbe m) c) (f := fun _ => (1:ℝ))
    (fun m => (stripWeakProbe (bulkSmallCountProbe m)).continuous.measurable.aestronglyMeasurable)
    (integrable_const _) (fun m => Filter.Eventually.of_forall (stripWeakProbe_norm_le (bulkSmallCountProbe m)))
    (Filter.Eventually.of_forall (fun c => by
      let M := (show FiniteMeasure BulkWallXY from c).val.real univ
      change Tendsto (fun m : ℕ => Real.exp (-(∫ _ : BulkWallXY,
        ((bulkSmallCountProbe m default : NNReal):ℝ) ∂(show FiniteMeasure BulkWallXY from c).val))) atTop (𝓝 1)
      simp only [bulkSmallCountProbe,BoundedContinuousFunction.const_apply,NNReal.coe_div,NNReal.coe_one,
        NNReal.coe_add,NNReal.coe_natCast,integral_const,smul_eq_mul]
      have h : Tendsto (fun m : ℕ => M * (1/(m+1:ℝ))) atTop (𝓝 0) := by simpa using ht.const_mul M
      simpa [M] using h.neg.rexp))
  simpa using H

lemma stripWeakSector_mono {S : Set BulkWallXY} {k m : ℕ} (h : k ≤ m) :
    stripWeakSector S k ⊆ stripWeakSector S m := by
  intro x hx
  rcases Set.mem_iUnion.mp hx with ⟨j,hj⟩
  rcases Set.mem_iUnion.mp hj with ⟨hk,hx⟩
  exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr
    ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (Nat.succ_le_succ h)),hx⟩⟩

lemma bulkRef_sector_tail_tendsto (m : Measure BulkWallXY) (K : BulkWallXY → BulkWallXY → ℂ)
    (D : BulkProjectionDppLaw m K) (S : Set BulkWallXY) (hS : IsCompact S) :
    Tendsto (fun k : ℕ => (D.windowLaw S hS : Measure BulkWallCountState).real
      (stripWeakSector S k)ᶜ) atTop (𝓝 0) := by
  letI := D.probability
  let A (k : ℕ) := (D.window S) ⁻¹' (stripWeakSector S k)ᶜ
  have hA (k) : MeasurableSet (A k) :=
    D.window_measurable S hS (isCompact_stripWeakSector hS k).isClosed.measurableSet.compl
  have H := tendsto_integral_of_dominated_convergence (μ := D.law) (fun _ => (1:ℝ))
    (F := fun k => (A k).indicator (fun _ => (1:ℝ))) (f := fun _ => (0:ℝ))
    (fun k => (measurable_const.indicator (hA k)).aestronglyMeasurable) (integrable_const _)
    (fun k => by filter_upwards [] with c; by_cases hc : c ∈ A k <;> simp [hc])
    (by
      filter_upwards [D.window_finite_count S hS] with c hc
      obtain ⟨j,hj⟩ := hc
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_ge_atTop j] with k h
      exact (indicator_of_notMem
        (show c ∉ A k from fun hn => hn (stripWeakSector_mono h hj)) _).symm)
  simp only [integral_indicator (hA _),integral_const,smul_eq_mul,mul_one,Measure.real,
    Measure.restrict_apply_univ,mul_zero] at H
  have he (k : ℕ) : (D.windowLaw S hS : Measure BulkWallCountState).real (stripWeakSector S k)ᶜ =
      (D.law (A k)).toReal := by
    change (D.law.map (D.window S) (stripWeakSector S k)ᶜ).toReal = _
    rw [Measure.map_apply (D.window_measurable S hS) (isCompact_stripWeakSector hS k).isClosed.measurableSet.compl]
  simp_rw [he]
  exact H

theorem bulkActualDpp_shared_compact (y a : ℝ) (ha : Real.sqrt 2 ≤ a) (hy : y^2 < 2)
    (D : BulkProjectionDppLaw bulkHalfPlane (fun x z => bulkPrintedKernel y a x.1 x.2 z.1 z.2))
    (S : Set BulkWallXY) (hS : IsCompact S)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ K : Set BulkWallCountState, IsCompact K ∧
      (D.windowLaw S hS : Measure BulkWallCountState).real Kᶜ < ε ∧
      ∀ᶠ n in atTop, (bulkActualDppLaw n y a S hS.isClosed.measurableSet :
        Measure BulkWallCountState).real Kᶜ < ε := by
  let c := 1-Real.exp (-1)
  have hc : 0 < c := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let ν := D.windowLaw S hS
  have T := bulkReference_count_probe_tendsto_one ν
  have Tp := bulkRef_sector_tail_tendsto _ _ D S hS
  obtain ⟨m,hm,hm'⟩ := ((T.eventually (Ioi_mem_nhds
    (show 1-ε*c/2 < 1 by linarith [mul_pos hε hc]))).and
    (Tp.eventually (Iio_mem_nhds hε))).exists
  refine ⟨stripWeakSector S m,isCompact_stripWeakSector hS m,hm',?_⟩
  have hS0 := hS.isClosed.measurableSet
  have hT := bulkActualDpp_probe_tendsto y a ha hy D S hS (bulkSmallCountProbe m)
  have hr : 1-ε*c/2 < (∫ c, stripWeakProbe (bulkSmallCountProbe m) c ∂(ν : Measure BulkWallCountState)) := hm
  filter_upwards [hT.eventually (Ioi_mem_nhds hr)] with n hn
  have hn' : 1-ε*c/2 < ∫ c, stripWeakProbe (bulkSmallCountProbe m) c ∂
      (bulkActualDppLaw n y a S hS0 : Measure BulkWallCountState) := hn
  rw [bulkActualWindow_count_probe] at hn'
  have hM := edgeCount_markov_small_transform (bulkDppChartProbability n y a)
    (bulkActualWindowCount n S) (measurable_bulkActualWindowCount n S hS0) m
  have ht : (bulkDppChartProbability n y a).real {x | m+1 ≤ bulkActualWindowCount n S x} < ε := by
    apply (lt_of_mul_lt_mul_left ?_ hc.le)
    change c*(bulkDppChartProbability n y a).real {x | m+1 ≤ bulkActualWindowCount n S x} < c*ε
    change c*(bulkDppChartProbability n y a).real {x | m+1 ≤ bulkActualWindowCount n S x} ≤ _ at hM
    linarith [mul_pos hε hc]
  change ((bulkDppChartProbability n y a).map (bulkActualDppState n S)).real (stripWeakSector S m)ᶜ < ε
  rw [Measure.real,Measure.map_apply (measurable_bulkActualDppState n S hS0)
    (isCompact_stripWeakSector hS m).isClosed.measurableSet.compl]
  apply lt_of_le_of_lt _ ht
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  by_contra hn
  have hn' : bulkActualWindowCount n S x ≤ m := by simpa only [mem_setOf_eq,not_le,Nat.lt_succ_iff] using hn
  exact hx (stripWeakFilteredTuple_mem_sector S S x m hn' (fun _ h => h))

theorem bulkActual_ginibre_converges_on_compact_windows (y a : ℝ)
    (ha : Real.sqrt 2 ≤ a) (hy : y^2 < 2)
    (HP : BulkWallClassicalPlancherel) (HD : BulkClassicalProjectionDpp) :
    ∃ D : BulkProjectionDppLaw bulkHalfPlane (fun x z => bulkPrintedKernel y a x.1 x.2 z.1 z.2),
      ∀ S : Set BulkWallXY, ∀ hS : IsCompact S,
        Tendsto (fun n => bulkActualDppLaw n y a S hS.isClosed.measurableSet) atTop
          (𝓝 (D.windowLaw S hS)) := by
  obtain ⟨D⟩ := bulkActual_projection_dpp_reference y a ha HP HD
  exact ⟨D,fun S hS => stripWeak_tendsto_of_compact_and_probes _ _
    (bulkActualDpp_probe_tendsto y a ha hy D S hS)
    (bulkActualDpp_shared_compact y a ha hy D S hS)⟩

#print axioms bulkActual_ginibre_converges_on_compact_windows
end
end GinibreWall
