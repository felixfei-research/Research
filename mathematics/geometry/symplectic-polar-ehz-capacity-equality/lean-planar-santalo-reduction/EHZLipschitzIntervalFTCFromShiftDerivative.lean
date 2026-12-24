import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

open scoped NNReal

open Set MeasureTheory Filter
open scoped Topology

namespace EHZQuarterTurn

private theorem derivative_of_real_add_shift {f : ℝ → ℝ} {r d : ℝ}
    (hd : HasDerivAt f d r) :
    HasDerivAt (fun t => f (r + t)) d 0 := by
  have hd' : HasDerivAt f d ((fun t : ℝ => r + t) 0) := by
    simpa only [add_zero] using hd
  have hs : HasDerivAt (fun t : ℝ => r + t) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add r
  simpa only [Function.comp_apply, mul_one] using hd'.comp 0 hs

private theorem real_add_shift_lipschitz {f : ℝ → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (p : ℝ) :
    LipschitzWith C (fun t => f (p + t)) := by
  refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
  calc
    dist (f (p + x)) (f (p + y)) ≤ C * dist (p + x) (p + y) :=
      hf.dist_le_mul _ _
    _ = _ := by simp only [Real.dist_eq, add_sub_add_left_eq_sub]

/-- The actual a.e. derivative of a globally Lipschitz function integrates
to its endpoint increment. The hypotheses are on the integration interval
only. The proof differentiates a translated interval in two ways, avoiding
any C¹ replacement or an assumed a.e. fundamental theorem. -/
theorem integral_eq_sub_of_lipschitz_ae_hasDerivAt
    {f g : ℝ → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) {a b : ℝ} (hab : a ≤ b)
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioc a b)))
    (hd : ∀ᵐ t ∂(volume.restrict (Ioc a b)), HasDerivAt f (g t) t) :
    IntervalIntegrable g volume a b ∧ (∫ t in a..b, g t) = f b - f a := by
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  let F : ℝ → ℝ → ℝ := fun s t => f (t + s)
  let J : ℝ → ℝ := fun s => ∫ t, F s t ∂μ
  let A : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, f t
  have hFi (s : ℝ) : AEStronglyMeasurable (F s) μ :=
    (hf.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
  have hF0 : Integrable (F 0) μ := by
    simpa only [F, μ, add_zero] using (hf.continuous.intervalIntegrable a b).1
  have hnn : Real.nnabs (C : ℝ) = C := by
    apply Subtype.ext
    exact abs_of_nonneg C.coe_nonneg
  have hLip : ∀ᵐ t ∂μ, LipschitzOnWith (Real.nnabs (C : ℝ))
      (F · t) (Metric.ball (0 : ℝ) 1) := by
    filter_upwards [] with t
    rw [hnn]
    exact (real_add_shift_lipschitz hf t).lipschitzOnWith
  have hFD : ∀ᵐ t ∂μ, HasDerivAt (F · t) (g t) 0 := by
    filter_upwards [hd] with t ht
    exact derivative_of_real_add_shift ht
  obtain ⟨hgi, hdJ⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (F := F) (μ := μ) (x₀ := (0 : ℝ)) (bound := fun _ : ℝ => (C : ℝ))
    (show (0 : ℝ) < 1 by norm_num) (Eventually.of_forall hFi) hF0 hgm hLip
    (integrable_const (C : ℝ)) hFD
  have hA (u : ℝ) : HasDerivAt A (f u) u :=
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable 0 u)
      hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have hJ (s : ℝ) : J s = A (b + s) - A (a + s) := by
    change (∫ t in Ioc a b, f (t + s)) = _
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_comp_add_right]
    exact (intervalIntegral.integral_interval_sub_left
      (hf.continuous.intervalIntegrable 0 (b + s))
      (hf.continuous.intervalIntegrable 0 (a + s))).symm
  have hdJ' : HasDerivAt J (f b - f a) 0 :=
    ((derivative_of_real_add_shift (hA b)).sub
      (derivative_of_real_add_shift (hA a))).congr_of_eventuallyEq
      (Eventually.of_forall hJ)
  have heq : (∫ t, g t ∂μ) = f b - f a := hdJ.deriv.symm.trans hdJ'.deriv
  exact ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hgi,
    (intervalIntegral.integral_of_le hab).trans heq⟩

/-- Closed-interval version: extend by the explicit clamping projection.
Only the derivative a.e. on the open interval is used; no endpoint or
global regularity of the chosen derivative representative is needed. -/
theorem integral_eq_sub_of_lipschitzOn_Icc_ae_hasDerivAt
    {f g : ℝ → ℝ} {C : ℝ≥0} {a b : ℝ} (hab : a ≤ b)
    (hf : LipschitzOnWith C f (Icc a b))
    (hgm : AEStronglyMeasurable g (volume.restrict (Ioo a b)))
    (hd : ∀ᵐ t ∂(volume.restrict (Ioo a b)), HasDerivAt f (g t) t) :
    IntervalIntegrable g volume a b ∧ (∫ t in a..b, g t) = f b - f a := by
  let r : ℝ → ℝ := fun x => max a (min x b)
  let f₀ : ℝ → ℝ := fun x => f (r x)
  have hrLip : LipschitzWith 1 r := (LipschitzWith.id.min_const b).const_max a
  have hrmem (x : ℝ) : r x ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hre (x : ℝ) (hx : x ∈ Icc a b) : r x = x := by
    dsimp [r]
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hL : LipschitzWith C f₀ := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    calc
      dist (f₀ x) (f₀ y) ≤ C * dist (r x) (r y) :=
        hf.dist_le_mul (r x) (hrmem x) (r y) (hrmem y)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
        simpa only [NNReal.coe_one, one_mul] using hrLip.dist_le_mul x y
  have hEqμ : (volume : Measure ℝ).restrict (Ioo a b) = volume.restrict (Ioc a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hdd : ∀ᵐ t ∂(volume.restrict (Ioo a b)), HasDerivAt f₀ (g t) t := by
    filter_upwards [hd, ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo a b))]
      with t ht htab
    refine ht.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds htab] with x hx
    change f (r x) = f x
    rw [hre x (Ioo_subset_Icc_self hx)]
  rw [hEqμ] at hgm hdd
  obtain ⟨hi, he⟩ := integral_eq_sub_of_lipschitz_ae_hasDerivAt hL hab hgm hdd
  exact ⟨hi, by simpa only [f₀, hre a ⟨le_rfl, hab⟩, hre b ⟨hab, le_rfl⟩] using he⟩

#print axioms integral_eq_sub_of_lipschitz_ae_hasDerivAt
#print axioms integral_eq_sub_of_lipschitzOn_Icc_ae_hasDerivAt

end EHZQuarterTurn
