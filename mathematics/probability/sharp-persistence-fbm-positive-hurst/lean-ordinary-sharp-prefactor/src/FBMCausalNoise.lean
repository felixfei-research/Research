import FBMState
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Exact deterministic causal sources for the two-aggregate Gaussian state.
An isonormal realization takes the displayed L² inner products to covariance.
This file computes the actual OU/filtered-noise overlaps, including the
endpoint-centered cross term; it does not postulate an endpoint kernel.
-/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

abbrev WhiteTime := Lp ℝ 2 (volume : Measure ℝ)

def timeExp (r t : ℝ) (u : ℝ) : ℝ :=
  (Iic t).indicator (fun u ↦ Real.exp (r * (u - t))) u

@[fun_prop] theorem measurable_timeExp (r t : ℝ) : Measurable (timeExp r t) := by
  unfold timeExp
  exact (by fun_prop : Measurable (fun u : ℝ ↦ Real.exp (r * (u - t)))).indicator measurableSet_Iic

/-- The two causal histories overlap on the earlier half-line only. -/
theorem timeExp_product {p q t s : ℝ} (ht : t ≤ s) :
    (fun u ↦ timeExp p t u * timeExp q s u) =
      (Iic t).indicator (fun u ↦ Real.exp (-(p*t+q*s)) * Real.exp ((p+q)*u)) := by
  classical
  funext u
  by_cases h : u ≤ t
  · have h' : u ≤ s := h.trans ht
    simp only [timeExp, indicator_of_mem (show u ∈ Iic t from h),
      indicator_of_mem (show u ∈ Iic s from h'), ← Real.exp_add]
    congr 1
    ring
  · simp only [timeExp, indicator_of_notMem (show u ∉ Iic t from h), zero_mul]

theorem timeExp_memLp {r : ℝ} (hr : 0 < r) (t : ℝ) :
    MemLp (timeExp r t) 2 (volume : Measure ℝ) := by
  refine (memLp_two_iff_integrable_sq (measurable_timeExp r t).aestronglyMeasurable).mpr ?_
  simp only [pow_two, timeExp_product (p := r) (q := r) (t := t) (s := t) le_rfl]
  rw [integrable_indicator_iff measurableSet_Iic]
  exact (integrableOn_exp_mul_Iic (add_pos hr hr) t).const_mul _

def expVector (r t : ℝ) (hr : 0 < r) : WhiteTime :=
  (timeExp_memLp hr t).toLp (timeExp r t)

theorem integral_timeExp_mul {p q t s : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : t ≤ s) :
    (∫ u : ℝ, timeExp p t u * timeExp q s u) =
      Real.exp (-q * (s-t))/(p+q) := by
  rw [timeExp_product ht, integral_indicator measurableSet_Iic, integral_const_mul,
    integral_exp_mul_Iic (add_pos hp hq)]
  rw [← mul_div_assoc, ← Real.exp_add]
  congr 2
  ring

theorem inner_expVector {p q t s : ℝ} (hp : 0 < p) (hq : 0 < q) (ht : t ≤ s) :
    ⟪expVector p t hp, expVector q s hq⟫_ℝ = Real.exp (-q * (s-t))/(p+q) := by
  rw [L2.inner_def, ← integral_timeExp_mul hp hq ht]
  apply integral_congr_ae
  filter_upwards [(timeExp_memLp hp t).coeFn_toLp, (timeExp_memLp hq s).coeFn_toLp] with u hu hv
  change ⟪((timeExp_memLp hp t).toLp (timeExp p t)) u,
    ((timeExp_memLp hq s).toLp (timeExp q s)) u⟫_ℝ = timeExp p t u * timeExp q s u
  rw [hu, hv]
  simp [mul_comm]

def fastVector (lam t : ℝ) (hlam : 0 < lam) : WhiteTime :=
  Real.sqrt (2*lam) • expVector lam t hlam

def slowVector (b ρ lam t : ℝ) (hρ : 0 < ρ) (hlam : 0 < lam) : WhiteTime :=
  (b * Real.sqrt (2*lam) / (lam-ρ)) • (expVector ρ t hρ - expVector lam t hlam)

theorem inner_fastVector {lam t s : ℝ} (hlam : 0 < lam) (ht : t ≤ s) :
    ⟪fastVector lam t hlam, fastVector lam s hlam⟫_ℝ = Real.exp (-lam*(s-t)) := by
  unfold fastVector
  simp only [real_inner_smul_left, real_inner_smul_right, inner_expVector hlam hlam ht]
  rw [← mul_assoc, ← pow_two, Real.sq_sqrt (by positivity)]
  rw [show lam + lam = 2*lam by ring]
  field_simp

theorem inner_fastVector_all {lam t s : ℝ} (hlam : 0 < lam) :
    ⟪fastVector lam t hlam, fastVector lam s hlam⟫_ℝ = Real.exp (-lam*|s-t|) := by
  rcases le_total t s with h | h
  · rw [inner_fastVector hlam h, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [real_inner_comm, inner_fastVector hlam h, abs_of_nonpos (sub_nonpos.mpr h)]
    congr 1
    ring

/-- The filtered-noise covariance for every pair of real times, ordered form.
It is computed from causal L² kernels, not supplied as an assumption. -/
theorem inner_slowVector {b ρ lam t s : ℝ} (hρ : 0 < ρ) (hρlam : ρ < lam) (ht : t ≤ s) :
    ⟪slowVector b ρ lam t hρ (hρ.trans hρlam),
      slowVector b ρ lam s hρ (hρ.trans hρlam)⟫_ℝ =
      b^2 / (lam^2 - ρ^2) * ((lam/ρ)*Real.exp (-ρ*(s-t)) - Real.exp (-lam*(s-t))) := by
  have hlam := hρ.trans hρlam
  unfold slowVector
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    inner_expVector hρ hρ ht, inner_expVector hρ hlam ht,
    inner_expVector hlam hρ ht, inner_expVector hlam hlam ht]
  have coeff : (b * Real.sqrt (2*lam) / (lam-ρ)) ^ 2 = b^2 * (2*lam) / (lam-ρ)^2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  rw [← mul_sub, ← mul_assoc, ← pow_two, coeff]
  have hsq : 0 < lam^2 - ρ^2 := sub_pos.mpr (pow_lt_pow_left₀ hρlam hρ.le two_ne_zero)
  field_simp [hρ.ne', hlam.ne', (sub_pos.mpr hρlam).ne', hsq.ne',
    (add_pos hρ hρ).ne', (add_pos hρ hlam).ne', (add_pos hlam hρ).ne', (add_pos hlam hlam).ne']
  ring

theorem inner_slowVector_all {b ρ lam t s : ℝ} (hρ : 0 < ρ) (hρlam : ρ < lam) :
    ⟪slowVector b ρ lam t hρ (hρ.trans hρlam),
      slowVector b ρ lam s hρ (hρ.trans hρlam)⟫_ℝ =
      b^2 / (lam^2 - ρ^2) * ((lam/ρ)*Real.exp (-ρ*|s-t|) - Real.exp (-lam*|s-t|)) := by
  rcases le_total t s with h | h
  · rw [inner_slowVector hρ hρlam h, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [real_inner_comm, inner_slowVector hρ hρlam h, abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub]

theorem slowVector_norm_sq {b ρ lam t : ℝ} (hρ : 0 < ρ) (hρlam : ρ < lam) :
    ‖slowVector b ρ lam t hρ (hρ.trans hρlam)‖ ^ 2 = b^2 / (ρ * (ρ+lam)) := by
  rw [← real_inner_self_eq_norm_sq, inner_slowVector hρ hρlam le_rfl]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one]
  have hlam := hρ.trans hρlam
  have hsq : 0 < lam^2 - ρ^2 := sub_pos.mpr (pow_lt_pow_left₀ hρlam hρ.le two_ne_zero)
  field_simp [hρ.ne', hsq.ne', (add_pos hρ hlam).ne']
  ring

/-- Past aggregate to later fast coordinate. At lag zero this is kappa. -/
theorem inner_slow_fast {b ρ lam t s : ℝ} (hρ : 0 < ρ) (hρlam : ρ < lam) (ht : t ≤ s) :
    ⟪slowVector b ρ lam t hρ (hρ.trans hρlam), fastVector lam s (hρ.trans hρlam)⟫_ℝ =
      b/(ρ+lam)*Real.exp (-lam*(s-t)) := by
  have hlam := hρ.trans hρlam
  unfold slowVector fastVector
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_expVector hρ hlam ht, inner_expVector hlam hlam ht]
  have hc : (b * Real.sqrt (2*lam) / (lam-ρ)) * Real.sqrt (2*lam) = b*(2*lam)/(lam-ρ) := by
    rw [div_mul_eq_mul_div₀, mul_assoc, ← pow_two, Real.sq_sqrt (by positivity)]
  rw [← mul_assoc, mul_comm (Real.sqrt (2*lam)) (b * Real.sqrt (2*lam) / (lam-ρ)), hc]
  field_simp [(add_pos hρ hlam).ne', (add_pos hlam hlam).ne', (sub_pos.mpr hρlam).ne']
  ring

/-- Actual unnormalized whitened residual of a single channel. -/
def residualVector (b ρ lam t : ℝ) (hρ : 0 < ρ) (hlam : 0 < lam) : WhiteTime :=
  slowVector b ρ lam t hρ hlam - (b/(ρ+lam)) • fastVector lam t hlam

theorem inner_fast_residual {b ρ lam t s : ℝ} (hρ : 0 < ρ) (hρlam : ρ < lam) (ht : t ≤ s) :
    ⟪fastVector lam t (hρ.trans hρlam), residualVector b ρ lam s hρ (hρ.trans hρlam)⟫_ℝ =
      (b/(ρ+lam) + b/(lam-ρ)) * (Real.exp (-ρ*(s-t)) - Real.exp (-lam*(s-t))) := by
  have hlam := hρ.trans hρlam
  unfold residualVector slowVector fastVector
  simp only [inner_sub_right, real_inner_smul_right, real_inner_smul_left,
    inner_expVector hlam hρ ht, inner_expVector hlam hlam ht]
  have hs : Real.sqrt (2*lam) * Real.sqrt (2*lam) = 2*lam := by
    rw [← pow_two, Real.sq_sqrt (by positivity)]
  have hc : (b * Real.sqrt (2*lam) / (lam-ρ)) * Real.sqrt (2*lam) = b*(2*lam)/(lam-ρ) := by
    rw [div_mul_eq_mul_div₀, mul_assoc, hs]
  rw [← mul_sub, ← mul_assoc (b * Real.sqrt (2*lam) / (lam-ρ)) (Real.sqrt (2*lam)), hc]
  rw [← mul_assoc (Real.sqrt (2*lam)) (Real.sqrt (2*lam)), hs]
  field_simp [(add_pos hρ hlam).ne', (add_pos hlam hρ).ne',
    (add_pos hlam hlam).ne', (sub_pos.mpr hρlam).ne']
  ring

/-- A real-time innovation has zero overlap with every earlier causal source.
In a jointly Gaussian realization this is the past/future independence input. -/
theorem inner_exp_innovation_zero {p q u t s : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hut : u ≤ t) (hts : t ≤ s) :
    ⟪expVector p u hp,
      expVector q s hq - Real.exp (-q*(s-t)) • expVector q t hq⟫_ℝ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, inner_expVector hp hq (hut.trans hts),
    inner_expVector hp hq hut, ← mul_div_assoc, ← Real.exp_add]
  have h : -q*(s-u) = -q*(s-t) + -q*(t-u) := by ring
  rw [← h, sub_self]

#print axioms inner_slowVector_all
#print axioms inner_fast_residual
#print axioms inner_exp_innovation_zero

end PositiveHurstFBM
