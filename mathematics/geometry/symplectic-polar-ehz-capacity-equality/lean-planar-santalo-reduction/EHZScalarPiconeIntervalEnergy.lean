import EHZLipschitzIntervalFTCFromShiftDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

noncomputable section

open scoped NNReal

open Set MeasureTheory Filter
open scoped Topology

namespace EHZQuarterTurn

theorem interval_integrable_measurable_bounded_Ioc
    {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) (hf : Measurable f) (D : ℝ)
    (hD : ∀ t ∈ Ioc a b, ‖f t‖ ≤ D) :
    IntervalIntegrable f volume a b := by
  refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr ?_
  exact IntegrableOn.of_bound measure_Ioc_lt_top hf.aestronglyMeasurable D
    (ae_restrict_of_forall_mem measurableSet_Ioc hD)

theorem lipschitzOn_Icc_of_continuous_derivative
    {a b : ℝ} {f g : ℝ → ℝ}
    (hd : ∀ t ∈ Icc a b, HasDerivAt f (g t) t)
    (hc : ContinuousOn g (Icc a b)) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (Icc a b) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨R.toNNReal, (convex_Icc a b).lipschitzOnWith_of_nnnorm_deriv_le
    (fun t ht => (hd t ht).differentiableAt) ?_⟩
  intro t ht
  apply NNReal.coe_le_coe.mp
  change ‖deriv f t‖ ≤ (R.toNNReal : ℝ)
  rw [(hd t ht).deriv]
  exact (hR t ht).trans (Real.le_coe_toNNReal R)

theorem lipschitzOn_Icc_real_mul {a b : ℝ} {f g : ℝ → ℝ} {Cf Cg : ℝ≥0}
    (hf : LipschitzOnWith Cf f (Icc a b)) (hg : LipschitzOnWith Cg g (Icc a b)) :
    ∃ Cp : ℝ≥0, LipschitzOnWith Cp (fun t => f t * g t) (Icc a b) := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨S, hS⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  let U : ℝ := max R 0
  let V : ℝ := max S 0
  have hu : 0 ≤ U := le_max_right _ _
  have hv : 0 ≤ V := le_max_right _ _
  have habf (t : ℝ) (ht : t ∈ Icc a b) : |f t| ≤ U := by
    simpa only [Real.norm_eq_abs] using (hR t ht).trans (le_max_left R 0)
  have habg (t : ℝ) (ht : t ∈ Icc a b) : |g t| ≤ V := by
    simpa only [Real.norm_eq_abs] using (hS t ht).trans (le_max_left S 0)
  refine ⟨⟨U * Cg + V * Cf, add_nonneg (mul_nonneg hu Cg.coe_nonneg)
    (mul_nonneg hv Cf.coe_nonneg)⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  change dist (f x * g x) (f y * g y) ≤ (U * Cg + V * Cf) * dist x y
  simp only [Real.dist_eq]
  have hff : |f x - f y| ≤ (Cf : ℝ) * |x - y| := by
    simpa only [Real.dist_eq] using hf.dist_le_mul x hx y hy
  have hgg : |g x - g y| ≤ (Cg : ℝ) * |x - y| := by
    simpa only [Real.dist_eq] using hg.dist_le_mul x hx y hy
  calc
    |f x * g x - f y * g y| =
        |f x * (g x - g y) + g y * (f x - f y)| := by congr 1 <;> ring
    _ ≤ |f x * (g x - g y)| + |g y * (f x - f y)| := abs_add_le _ _
    _ ≤ U * ((Cg : ℝ) * |x - y|) + V * ((Cf : ℝ) * |x - y|) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul (habf x hx) hgg (abs_nonneg _) hu)
        (mul_le_mul (habg y hy) hff (abs_nonneg _) hv)
    _ = _ := by ring

/-- Integral Picone identity for a genuine Lipschitz Dirichlet function,
using a smooth logarithmic derivative with the exact Riccati identity.
This is valid for a merely measurable a.e. derivative representative. -/
theorem exact_interval_picones_energy
    {a b : ℝ} (hab : a ≤ b) (f g q : ℝ → ℝ) (L : ℝ≥0) (D lam : ℝ)
    (hf : LipschitzWith L f) (hfa : f a = 0) (hfb : f b = 0)
    (hgm : Measurable g) (hgb : ∀ t, |g t| ≤ D)
    (hfd : ∀ᵐ t ∂volume, HasDerivAt f (g t) t)
    (hqm : Measurable q)
    (hqd : ∀ t ∈ Icc a b, HasDerivAt q (-lam ^ 2 - q t ^ 2) t) :
    IntervalIntegrable (fun t => (g t - f t * q t) ^ 2) volume a b ∧
      (∫ t in a..b, (g t - f t * q t) ^ 2) =
        (∫ t in a..b, g t ^ 2) - lam ^ 2 * (∫ t in a..b, f t ^ 2) := by
  have hD : 0 ≤ D := (abs_nonneg (g a)).trans (hgb a)
  have hqc : ContinuousOn q (Icc a b) :=
    fun t ht => (hqd t ht).continuousAt.continuousWithinAt
  obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨Cq, hCq⟩ := isCompact_Icc.exists_bound_of_continuousOn hqc
  have hCf0 : 0 ≤ Cf := (norm_nonneg (f a)).trans (hCf a ⟨le_rfl, hab⟩)
  have hCq0 : 0 ≤ Cq := (norm_nonneg (q a)).trans (hCq a ⟨le_rfl, hab⟩)
  have hfabs (t : ℝ) (ht : t ∈ Icc a b) : |f t| ≤ Cf := by
    simpa only [Real.norm_eq_abs] using hCf t ht
  have hqabs (t : ℝ) (ht : t ∈ Icc a b) : |q t| ≤ Cq := by
    simpa only [Real.norm_eq_abs] using hCq t ht
  let R : ℝ → ℝ := fun t => (g t - f t * q t) ^ 2
  have hRm : Measurable R := (hgm.sub (hf.continuous.measurable.mul hqm)).pow_const 2
  have hRi : IntervalIntegrable R volume a b := by
    refine interval_integrable_measurable_bounded_Ioc hab R hRm ((D + Cf * Cq) ^ 2) ?_
    intro t ht
    have hle : |g t - f t * q t| ≤ D + Cf * Cq := by
      calc
        _ ≤ |g t| + |f t * q t| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_mul]
          exact add_le_add (hgb t) (mul_le_mul
            (hfabs t (Ioc_subset_Icc_self ht)) (hqabs t (Ioc_subset_Icc_self ht))
            (abs_nonneg _) hCf0)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (g t - f t * q t)) hle 2
  have hg2 : IntervalIntegrable (fun t => g t ^ 2) volume a b := by
    refine interval_integrable_measurable_bounded_Ioc hab _ (hgm.pow_const 2) (D ^ 2) ?_
    intro t _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (g t)) (hgb t) 2
  have hf2 : IntervalIntegrable (fun t => f t ^ 2) volume a b := (hf.continuous.pow 2).intervalIntegrable a b
  have hlamf2 : IntervalIntegrable (fun t => lam ^ 2 * f t ^ 2) volume a b :=
    (continuous_const.mul (hf.continuous.pow 2)).intervalIntegrable a b
  let F : ℝ → ℝ := fun t => (f t * f t) * q t
  let G : ℝ → ℝ := fun t =>
    (g t * f t + f t * g t) * q t + (f t * f t) * (-lam ^ 2 - q t ^ 2)
  have hGm : Measurable G :=
    (((hgm.mul hf.continuous.measurable).add (hf.continuous.measurable.mul hgm)).mul hqm).add
      ((hf.continuous.measurable.mul hf.continuous.measurable).mul
        (measurable_const.sub (hqm.pow_const 2)))
  obtain ⟨Cq', hCq'⟩ := lipschitzOn_Icc_of_continuous_derivative hqd
    (continuousOn_const.sub (hqc.pow 2))
  obtain ⟨Cf', hCf'⟩ := lipschitzOn_Icc_real_mul
    (hf.lipschitzOnWith : LipschitzOnWith L f (Icc a b))
    (hf.lipschitzOnWith : LipschitzOnWith L f (Icc a b))
  obtain ⟨CF, hF⟩ := lipschitzOn_Icc_real_mul hCf' hCq'
  have hG : ∀ᵐ t ∂(volume.restrict (Ioo a b)), HasDerivAt F (G t) t := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo a b)),
      ae_mono (Measure.restrict_le_self) hfd] with t ht hft
    exact (hft.mul hft).mul (hqd t (Ioo_subset_Icc_self ht))
  obtain ⟨hGi, hGint⟩ := integral_eq_sub_of_lipschitzOn_Icc_ae_hasDerivAt
    hab hF hGm.aestronglyMeasurable hG
  have hzero : (∫ t in a..b, G t) = 0 := by
    simpa only [F, hfa, hfb, zero_mul, sub_self] using hGint
  have hdef : (∫ t in a..b, R t + G t) =
      ∫ t in a..b, g t ^ 2 - lam ^ 2 * f t ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [R, G]
    ring
  rw [intervalIntegral.integral_add hRi hGi, hzero, add_zero,
    intervalIntegral.integral_sub hg2 hlamf2, intervalIntegral.integral_const_mul] at hdef
  exact ⟨hRi, hdef⟩

/-- Positive shifted sine comparison. Its argument is a convex combination
of the actual angular argument and π/2, so no endpoint division occurs. -/
def piconeLambda (e : ℝ) : ℝ := Real.pi / (Real.pi + 2 * e)
def piconeAngle (e t : ℝ) : ℝ := piconeLambda e * (t + e)
def piconeLogDerivative (e t : ℝ) : ℝ :=
  piconeLambda e * Real.cos (piconeAngle e t) / Real.sin (piconeAngle e t)

theorem piconeLambda_pos {e : ℝ} (he : 0 < e) : 0 < piconeLambda e :=
  div_pos Real.pi_pos (by linarith only [Real.pi_pos, he])

theorem piconeLambda_le_one {e : ℝ} (he : 0 < e) : piconeLambda e ≤ 1 :=
  (div_le_one (by linarith only [Real.pi_pos, he])).mpr (by linarith only [he])

theorem piconeAngle_convex_combination {e : ℝ} (he : 0 < e) (t : ℝ) :
    piconeAngle e t = piconeLambda e * t + (1 - piconeLambda e) * (Real.pi / 2) := by
  have hd : (Real.pi + 2 * e) ≠ 0 := (by linarith only [Real.pi_pos, he] :
    0 < Real.pi + 2 * e).ne'
  unfold piconeAngle piconeLambda
  field_simp [hd] <;> ring

theorem piconeAngle_interior {e t : ℝ} (he : 0 < e) (ht : t ∈ Icc 0 Real.pi) :
    piconeAngle e t ∈ Ioo 0 Real.pi := by
  refine ⟨mul_pos (piconeLambda_pos he) (add_pos_of_nonneg_of_pos ht.1 he), ?_⟩
  change Real.pi / (Real.pi + 2 * e) * (t + e) < Real.pi
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith only [Real.pi_pos, he])]
  exact mul_lt_mul_of_pos_left (by linarith only [ht.2, he]) Real.pi_pos

theorem measurable_piconeLogDerivative (e : ℝ) : Measurable (piconeLogDerivative e) := by
  have h : Continuous (piconeAngle e) := continuous_const.mul
    (continuous_id.add continuous_const)
  exact ((continuous_const.mul (Real.continuous_cos.comp h)).measurable).div
    (Real.continuous_sin.comp h).measurable

theorem hasDerivAt_piconeLogDerivative {e t : ℝ} (he : 0 < e) (ht : t ∈ Icc 0 Real.pi) :
    HasDerivAt (piconeLogDerivative e)
      (-piconeLambda e ^ 2 - piconeLogDerivative e t ^ 2) t := by
  let L := piconeLambda e
  let w := piconeAngle e t
  have hs : 0 < Real.sin w := Real.sin_pos_of_pos_of_lt_pi
    (piconeAngle_interior he ht).1 (piconeAngle_interior he ht).2
  have hw : HasDerivAt (piconeAngle e) L t := by
    simpa only [mul_one] using ((hasDerivAt_id t).add_const e).const_mul L
  have hn :
      HasDerivAt (fun z => L * Real.cos (piconeAngle e z))
        (L * (-Real.sin w * L)) t := by
    simpa only [Function.comp_def] using (((Real.hasDerivAt_cos (piconeAngle e t)).comp t hw).const_mul L)
  have hd : HasDerivAt (fun z => Real.sin (piconeAngle e z)) (Real.cos w * L) t := by
    simpa only [Function.comp_def] using ((Real.hasDerivAt_sin (piconeAngle e t)).comp t hw)
  refine (hn.div hd hs.ne').congr_deriv ?_
  change (L * (-Real.sin w * L) * Real.sin w -
    L * Real.cos w * (Real.cos w * L)) / Real.sin w ^ 2 =
      -L ^ 2 - (L * Real.cos w / Real.sin w) ^ 2
  field_simp [hs.ne'] <;> ring

/-- Exact residual on the original Dirichlet interval, not a
smooth approximation of f. -/
theorem picone_shifted_sine_exact_residual (f g : ℝ → ℝ) (L : ℝ≥0) (D e : ℝ)
    (he : 0 < e) (hf : LipschitzWith L f) (hf0 : f 0 = 0) (hfπ : f Real.pi = 0)
    (hgm : Measurable g) (hgb : ∀ t, |g t| ≤ D)
    (hfd : ∀ᵐ t ∂volume, HasDerivAt f (g t) t) :
    IntervalIntegrable (fun t => (g t - f t * piconeLogDerivative e t) ^ 2) volume 0 Real.pi ∧
      (∫ t in (0 : ℝ)..Real.pi, (g t - f t * piconeLogDerivative e t) ^ 2) =
        (∫ t in (0 : ℝ)..Real.pi, g t ^ 2) -
          piconeLambda e ^ 2 * (∫ t in (0 : ℝ)..Real.pi, f t ^ 2) :=
  exact_interval_picones_energy Real.pi_pos.le f g (piconeLogDerivative e) L D
    (piconeLambda e) hf hf0 hfπ hgm hgb hfd
    (measurable_piconeLogDerivative e) (fun t ht => hasDerivAt_piconeLogDerivative he ht)

#print axioms picone_shifted_sine_exact_residual

end EHZQuarterTurn
