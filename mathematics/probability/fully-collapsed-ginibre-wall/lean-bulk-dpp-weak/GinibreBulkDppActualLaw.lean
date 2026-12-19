import GinibreBulkDppReference
import GinibreBulkMicroscopicLaplace

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Real Matrix
namespace GinibreWall
noncomputable section
set_option maxHeartbeats 4200000

abbrev BulkActualConfig (n : ℕ) := Fin (n+1) → ℝ × ℝ

def bulkDppChartDensity (n : ℕ) (y a : ℝ) (x : BulkActualConfig n) : ℝ :=
  dens (bulkN n) (fun i => bulkPhysicalPoint n y a (x i))

lemma bulkDppChartDensity_nonneg (n : ℕ) (y a : ℝ) (x : BulkActualConfig n) :
    0 ≤ bulkDppChartDensity n y a x := by unfold bulkDppChartDensity dens; positivity

lemma bulkDppChartDensity_measurable (n : ℕ) (y a : ℝ) : Measurable (bulkDppChartDensity n y a) := by
  unfold bulkDppChartDensity dens Matrix.vandermonde
  have hm (i : Fin (n+1)) :
      Continuous (fun x : BulkActualConfig n => bulkPhysicalPoint n y a (x i)) := by
    unfold bulkPhysicalPoint bulkChart
    fun_prop
  exact ((Continuous.norm (continuous_id.matrix_det.comp
    (continuous_matrix (fun i j => (hm i).pow j.val)))).pow 2).measurable.mul
    (Finset.measurable_prod _ (fun i _ => (continuous_const.mul ((hm i).norm.pow 2)).rexp.measurable))

def bulkDppChartZ (n : ℕ) (y a : ℝ) : ℝ :=
  ∫ x, bulkDppChartDensity n y a x ∂bulkPhysicalMu (n+1)

lemma bulkDppChartZ_ne_zero (n : ℕ) (y a : ℝ) : bulkDppChartZ n y a ≠ 0 := by
  have h : bulkOriginalChartExpectation n y a (fun _ => (1:ℂ)) = 1 := by
    rw [bulkOriginalChartExpectation_det]
    simp only [one_mul,bulk_actual_density_total]
    exact inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero (n+1))
  unfold bulkOriginalChartExpectation at h
  simp only [one_mul] at h
  change ((∫ x, (bulkDppChartDensity n y a x:ℂ) ∂bulkPhysicalMu (n+1))) /
    (∫ x, (bulkDppChartDensity n y a x:ℂ) ∂bulkPhysicalMu (n+1)) = 1 at h
  rw [integral_complex_ofReal] at h
  intro hz
  have hzero : (∫ x, bulkDppChartDensity n y a x ∂bulkPhysicalMu (n+1)) = 0 := hz
  simp [hzero] at h

lemma bulkDppChartZ_pos (n : ℕ) (y a : ℝ) : 0 < bulkDppChartZ n y a :=
  lt_of_le_of_ne (integral_nonneg (bulkDppChartDensity_nonneg n y a)) (Ne.symm (bulkDppChartZ_ne_zero n y a))

lemma bulkDppChartDensity_integrable (n : ℕ) (y a : ℝ) :
    Integrable (bulkDppChartDensity n y a) (bulkPhysicalMu (n+1)) := by
  by_contra h
  exact bulkDppChartZ_ne_zero n y a (integral_undef h)

def bulkDppChartProbability (n : ℕ) (y a : ℝ) : Measure (BulkActualConfig n) :=
  (ENNReal.ofReal (bulkDppChartZ n y a))⁻¹ •
     (bulkPhysicalMu (n+1)).withDensity (fun x => ENNReal.ofReal (bulkDppChartDensity n y a x))

instance bulkDppChart_isProbability (n : ℕ) (y a : ℝ) : IsProbabilityMeasure (bulkDppChartProbability n y a) := by
  constructor
  unfold bulkDppChartProbability
  rw [Measure.smul_apply,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal (bulkDppChartDensity_integrable n y a)
      (Eventually.of_forall (bulkDppChartDensity_nonneg n y a)),smul_eq_mul]
  change (ENNReal.ofReal (bulkDppChartZ n y a))⁻¹ * ENNReal.ofReal (bulkDppChartZ n y a) = 1
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (bulkDppChartZ_pos n y a)).ne' ENNReal.ofReal_ne_top

lemma bulkDppChart_integral_probability (n : ℕ) (y a : ℝ) (F : BulkActualConfig n → ℂ) :
    (∫ x,F x ∂(bulkDppChartProbability n y a)) =
      bulkOriginalChartExpectation n y a F := by
  unfold bulkDppChartProbability bulkOriginalChartExpectation
  rw [integral_smul_measure,integral_withDensity_eq_integral_toReal_smul
      (f := fun x : BulkActualConfig n => ENNReal.ofReal (bulkDppChartDensity n y a x))
      (ENNReal.measurable_ofReal.comp (bulkDppChartDensity_measurable n y a)) (by simp) F]
  simp_rw [ENNReal.toReal_inv,ENNReal.toReal_ofReal (bulkDppChartZ_pos n y a).le,
    ENNReal.toReal_ofReal (bulkDppChartDensity_nonneg n y a _)]
  change (bulkDppChartZ n y a)⁻¹ • (∫ x, bulkDppChartDensity n y a x • F x ∂_) =
    (∫ x, F x*(bulkDppChartDensity n y a x:ℂ) ∂_)/(∫ x, (bulkDppChartDensity n y a x:ℂ) ∂_)
  rw [integral_complex_ofReal]
  simp_rw [Complex.real_smul,mul_comm]
  rw [Complex.ofReal_inv,div_eq_mul_inv]
  exact mul_comm _ _


theorem bulkDppActual_chart_Laplace (n : ℕ) (y a : ℝ) (f : BulkWallXY → ℝ) :
    bulkActualMicroscopicLaplace n y a f =
      bulkOriginalChartExpectation n y a (fun x => ((Real.exp (-∑ i, f (x i)):ℝ):ℂ)) := by
  have hE : bulkOfficialConditionedLaPlace n y a (bulkPhysicalLaplaceWeight f) =
      bulkActualMicroscopicLaplace n y a f := by
    unfold bulkOfficialConditionedLaPlace bulkActualMicroscopicLaplace
    simp_rw [bulk_actual_physical_coordinates]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with z
    congr 1
    simp only [bulkPhysicalLaplaceWeight,Complex.ofReal_sub,Complex.ofReal_one,← add_sub_assoc,add_sub_cancel_left]
    rw [← Complex.ofReal_prod,← Real.exp_sum,Finset.sum_neg_distrib]
  rw [← hE,← bulk_actual_conditioned_chart_identity]
  unfold bulkConditionalChartLaplace bulkOriginalChartExpectation
  congr 1
  apply integral_congr_ae
  filter_upwards [] with x
  congr 1
  simp only [bulkPhysicalLaplaceWeight,Complex.ofReal_sub,Complex.ofReal_one,
    ← add_sub_assoc,add_sub_cancel_left]
  rw [← Complex.ofReal_prod,← Real.exp_sum,Finset.sum_neg_distrib]

def bulkActualDppState (n : ℕ) (S : Set BulkWallXY) (x : BulkActualConfig n) : BulkWallCountState :=
  stripWeakFilteredTuple S x

lemma measurable_bulkActualDppState (n : ℕ) (S : Set BulkWallXY) (hS : MeasurableSet S) :
    Measurable (bulkActualDppState n S) :=
  measurable_stripWeakFilteredTuple S hS _ (fun i => measurable_pi_apply i)

def bulkActualDppLaw (n : ℕ) (y a : ℝ) (S : Set BulkWallXY) (hS : MeasurableSet S) :
    ProbabilityMeasure BulkWallCountState :=
  ⟨(bulkDppChartProbability n y a).map (bulkActualDppState n S),
    ⟨by rw [Measure.map_apply (measurable_bulkActualDppState n S hS) MeasurableSet.univ]; simp⟩⟩

def BulkProjectionDppLaw.windowLaw {m : Measure BulkWallXY} {K : BulkWallXY → BulkWallXY → ℂ}
    (D : BulkProjectionDppLaw m K) (S : Set BulkWallXY) (hS : IsCompact S) :
    ProbabilityMeasure BulkWallCountState := by
  letI := D.probability
  exact ⟨D.law.map (D.window S),
    ⟨by rw [Measure.map_apply (D.window_measurable S hS) MeasurableSet.univ]; simp⟩⟩

lemma bulkActualDpp_probe_exact (n : ℕ) (y a : ℝ) (S : Set BulkWallXY) (hS : MeasurableSet S)
    (f : BoundedContinuousFunction BulkWallXY NNReal) :
    bulkActualMicroscopicLaplace n y a (S.indicator (fun p => (f p:ℝ))) =
      ∫ c, (stripWeakProbe f c:ℂ) ∂(bulkActualDppLaw n y a S hS : Measure BulkWallCountState) := by
  rw [bulkDppActual_chart_Laplace,← bulkDppChart_integral_probability]
  change _ = ∫ c, (stripWeakProbe f c:ℂ) ∂(bulkDppChartProbability n y a).map (bulkActualDppState n S)
  rw [integral_map (f := fun c => (stripWeakProbe f c:ℂ))
    (measurable_bulkActualDppState n S hS).aemeasurable
    ((Complex.continuous_ofReal.comp (stripWeakProbe f).continuous).measurable.aestronglyMeasurable)]
  simp_rw [bulkActualDppState,stripWeakProbe_filtered]

theorem bulkActualDpp_probe_tendsto (y a : ℝ) (ha : Real.sqrt 2 ≤ a) (hy : y^2 < 2)
    (D : BulkProjectionDppLaw bulkHalfPlane (fun x z => bulkPrintedKernel y a x.1 x.2 z.1 z.2))
    (S : Set BulkWallXY) (hS : IsCompact S) (f : BoundedContinuousFunction BulkWallXY NNReal) :
    Tendsto (fun n => ∫ c, stripWeakProbe f c ∂(bulkActualDppLaw n y a S hS.isClosed.measurableSet :
        Measure BulkWallCountState)) atTop
      (𝓝 (∫ c, stripWeakProbe f c ∂(D.windowLaw S hS : Measure BulkWallCountState))) := by
  let F := S.indicator (fun p => (f p:ℝ))
  have hme := hS.isClosed.measurableSet
  obtain ⟨L,hL⟩ := hS.bddAbove_image (continuous_abs.comp continuous_fst).continuousOn
  have hC : ∀ x ∈ S, |x.1| ≤ L := fun x hx => hL ⟨x,hx,rfl⟩
  have H := bulk_actual_ginibre_microscopic_Laplace y a L ha hy F
    ((NNReal.continuous_coe.measurable.comp f.continuous.measurable).indicator hme)
    (fun _ => indicator_nonneg (fun p _ => (f p).2) _)
    S hme (bulkHalfPlane_compact_finite S hS) hC (fun _ hx => indicator_of_notMem hx _)
  dsimp only [F] at H
  simp_rw [bulkActualDpp_probe_exact _ _ _ _ hme f, ← D.generating S hS f] at H
  have hR : (∫ c, (stripWeakProbe f (D.window S c):ℂ) ∂D.law) =
      ∫ c, (stripWeakProbe f c:ℂ) ∂(D.windowLaw S hS : Measure BulkWallCountState) := by
    change _ = ∫ c, (stripWeakProbe f c:ℂ) ∂D.law.map (D.window S)
    rw [integral_map (f := fun c => (stripWeakProbe f c:ℂ))
      (D.window_measurable S hS).aemeasurable
      ((Complex.continuous_ofReal.comp (stripWeakProbe f).continuous).measurable.aestronglyMeasurable)]
  rw [hR] at H
  simp_rw [integral_complex_ofReal] at H
  simpa only [Function.comp_def,Complex.ofReal_re] using (Complex.continuous_re.tendsto _).comp H

#print axioms bulkActualDpp_probe_tendsto

end
end GinibreWall
