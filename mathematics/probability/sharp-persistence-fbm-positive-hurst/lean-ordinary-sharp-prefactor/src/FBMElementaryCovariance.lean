import FBMAggregate
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.LinearCombination

/-!
Elementary original Lamperti covariance identification. This derives the
generalized binomial evaluation from the actual positive-Hurst tail recurrence
and summable derivative, rather than assuming the closed form.
-/

noncomputable section
set_option maxHeartbeats 450000

open Set Filter MeasureTheory
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PositiveHurstFBM

def tailPolynomialSum (H : PositiveHurst) (x : ℝ) : ℝ :=
  ∑' n : ℕ, binomTail H.h n * x^(n+2)

def tailPolynomialSlope (H : PositiveHurst) (x : ℝ) : ℝ :=
  ∑' n : ℕ, massA H.h n * x^(n+1)

def binomialFunction (H : PositiveHurst) (x : ℝ) : ℝ :=
  1 - (2*H.h)*x + 2 * tailPolynomialSum H x

def binomialSlope (H : PositiveHurst) (x : ℝ) : ℝ :=
  -(2*H.h) + 2 * tailPolynomialSlope H x

private theorem summable_mul_pow {a : ℕ → ℝ}
    (ha : Summable a) (ha₀ : ∀ n, 0 ≤ a n) {x : ℝ} (hx : |x| ≤ 1) (e : ℕ → ℕ) :
    Summable (fun n ↦ a n * x ^ (e n)) := by
  apply ha.of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha₀ n), abs_pow]
  exact mul_le_of_le_one_right (ha₀ n) (pow_le_one₀ (abs_nonneg _) hx)

private theorem summable_tailPolynomialSum (H : PositiveHurst) {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun n : ℕ ↦ binomTail H.h n * x^(n+2)) :=
  summable_mul_pow (summable_binomTail H.h H.hhalf H.hone)
    (fun n ↦ (binomTail_pos_of_hurst H.h H.hhalf H.hone n).le) hx (fun n ↦ n+2)

private theorem summable_tailPolynomialSlope (H : PositiveHurst) {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun n : ℕ ↦ massA H.h n * x^(n+1)) :=
  summable_mul_pow (summable_massA H.h H.hhalf H.hone)
    (fun n ↦ (massA_pos H.h H.hhalf H.hone n).le) hx (fun n ↦ n+1)

private theorem summable_tailPolynomialSlope_mul (H : PositiveHurst) {x : ℝ} (hx : |x| ≤ 1) :
    Summable (fun n : ℕ ↦ massA H.h n * x^(n+2)) :=
  summable_mul_pow (summable_massA H.h H.hhalf H.hone)
    (fun n ↦ (massA_pos H.h H.hhalf H.hone n).le) hx (fun n ↦ n+2)

theorem tailPolynomialSum_hasDeriv (H : PositiveHurst) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (tailPolynomialSum H) (tailPolynomialSlope H x) x := by
  unfold tailPolynomialSum tailPolynomialSlope
  refine hasDerivAt_tsum_of_isPreconnected
    (u := massA H.h) (g := fun (n : ℕ) (y : ℝ) ↦ binomTail H.h n * y^(n+2))
    (g' := fun (n : ℕ) (y : ℝ) ↦ massA H.h n * y^(n+1))
    (summable_massA H.h H.hhalf H.hone) isOpen_Ioo (convex_Ioo (-1 : ℝ) 1).isPreconnected
    ?_ ?_ (y₀ := 0) ?_ ?_ hx
  · intro n y hy
    convert (hasDerivAt_pow (n+2) y).const_mul (binomTail H.h n) using 1
    have hn : n+2-1 = n+1 := by omega
    simp only [massA, Nat.cast_add, Nat.cast_ofNat, hn]
    ring
  · intro n y hy
    have hA := (massA_pos H.h H.hhalf H.hone n).le
    have hY : |y| ≤ 1 := abs_le.mpr ⟨hy.1.le,hy.2.le⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hA, abs_pow]
    exact mul_le_of_le_one_right hA (pow_le_one₀ (abs_nonneg _) hY)
  · exact ⟨by norm_num, by norm_num⟩
  · exact summable_tailPolynomialSum H (by norm_num)

theorem tailPolynomial_ode (H : PositiveHurst) {x : ℝ} (hx : |x| ≤ 1) :
    (1-x) * tailPolynomialSlope H x =
      massA H.h 0*x - (2*H.h)*tailPolynomialSum H x := by
  have hShift : Summable (fun n : ℕ ↦ massA H.h (n+1) * x^(n+2)) :=
    summable_mul_pow ((summable_nat_add_iff 1).mpr (summable_massA H.h H.hhalf H.hone))
      (fun n ↦ (massA_pos H.h H.hhalf H.hone (n+1)).le) hx (fun n ↦ n+2)
  have hSplit : tailPolynomialSlope H x =
      massA H.h 0*x + ∑' n : ℕ, massA H.h (n+1) * x^(n+2) := by
    unfold tailPolynomialSlope
    symm
    simpa using (summable_tailPolynomialSlope H hx).sum_add_tsum_nat_add 1
  have hMul : x * tailPolynomialSlope H x = ∑' n : ℕ, massA H.h n * x^(n+2) := by
    unfold tailPolynomialSlope
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [show n+2 = n+1+1 by omega, pow_succ]
    ring
  have hSub : (∑' n : ℕ, massA H.h (n+1) * x^(n+2)) -
      (∑' n : ℕ, massA H.h n * x^(n+2)) = -(2*H.h)*tailPolynomialSum H x := by
    rw [← hShift.tsum_sub (summable_tailPolynomialSlope_mul H hx)]
    unfold tailPolynomialSum
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [← sub_mul, ← neg_sub, massA_drop]
    ring
  rw [sub_mul, one_mul, hMul, hSplit, add_sub_assoc, hSub] ; ring

theorem binomialFunction_hasDeriv (H : PositiveHurst) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (binomialFunction H) (binomialSlope H x) x := by
  unfold binomialFunction binomialSlope
  have h₁ := ((hasDerivAt_id x).const_mul (2*H.h)).const_sub 1
  have h₂ := (tailPolynomialSum_hasDeriv H hx).const_mul 2
  simpa using h₁.add h₂

theorem binomialFunction_ode (H : PositiveHurst) {x : ℝ} (hx : |x| ≤ 1) :
    (1-x) * binomialSlope H x = -(2*H.h) * binomialFunction H x := by
  have h₀ : massA H.h 0 = H.h*(2*H.h-1) := by
    norm_num [massA, binomTail_zero] ; ring
  unfold binomialSlope binomialFunction
  have hz := tailPolynomial_ode H hx
  rw [h₀] at hz
  linear_combination 2 * hz

private def binomialFactor (H : PositiveHurst) (x : ℝ) : ℝ :=
  Real.exp (-(2*H.h)*Real.log (1-x))

private theorem binomialFactor_hasDeriv (H : PositiveHurst) {x : ℝ} (hx : x < 1) :
    HasDerivAt (binomialFactor H) ((2*H.h)/(1-x) * binomialFactor H x) x := by
  have hlog := ((hasDerivAt_id x).const_sub 1).log (sub_pos.mpr hx).ne'
  have he := (hlog.const_mul (-(2*H.h))).exp
  convert he using 1
  simp [binomialFactor, div_eq_mul_inv] ; ring

theorem binomialFunction_eq_rpow (H : PositiveHurst) {x : ℝ} (hx : x ∈ Icc 0 1) :
    binomialFunction H x = (1-x) ^ (2*H.h) := by
  rcases hx.2.eq_or_lt with he | ht
  · subst x
    simp [binomialFunction, tailPolynomialSum, tsum_binomTail H.h H.hhalf H.hone,
      Real.zero_rpow (mul_pos zero_lt_two H.hpos).ne'] ; ring
  have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨(by norm_num : (-1 : ℝ) < 0).trans_le hx.1, ht⟩
  let g : ℝ → ℝ := fun y ↦ binomialFunction H y * binomialFactor H y
  have hg (y : ℝ) (hy : y ∈ Ioo (-1 : ℝ) 1) : HasDerivAt g 0 y := by
    have hh := hy.2
    have hbase := (binomialFunction_hasDeriv H hy).mul (binomialFactor_hasDeriv H hh)
    have ho := binomialFunction_ode H (abs_le.mpr ⟨hy.1.le,hy.2.le⟩)
    have hratio := (eq_div_iff (sub_pos.mpr hh).ne').mpr
      (by rwa [mul_comm] : binomialSlope H y * (1-y) = -(2*H.h)*binomialFunction H y)
    rw [hratio] at hbase
    convert hbase using 1
    ring
  have hConst : g x = g 0 := isOpen_Ioo.is_const_of_deriv_eq_zero
    (convex_Ioo (-1 : ℝ) 1).isPreconnected
    (fun y hy ↦ (hg y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hg y hy).deriv) hx' (by norm_num)
  have hg0 : g 0 = 1 := by simp [g, binomialFunction, binomialFactor, tailPolynomialSum]
  have hInv :
      binomialFactor H x * Real.exp (Real.log (1-x)*(2*H.h)) = 1 := by
    unfold binomialFactor
    rw [← Real.exp_add, show -(2*H.h)*Real.log (1-x) + Real.log (1-x)*(2*H.h) = 0 by ring,
      Real.exp_zero]
  rw [Real.rpow_def_of_pos (sub_pos.mpr ht)]
  calc
    binomialFunction H x = g x * Real.exp (Real.log (1-x)*(2*H.h)) := by
      change binomialFunction H x =
        (binomialFunction H x * binomialFactor H x) * Real.exp (Real.log (1-x)*(2*H.h))
      rw [mul_assoc, hInv, mul_one]
    _ = _ := by rw [hConst, hg0, one_mul]

theorem lamperti_covariance_exact (H : PositiveHurst) (t s : ℝ) :
    ⟪aggregateX H t, aggregateX H s⟫_ℝ =
      (1/2 : ℝ) * (Real.exp (-H.h*|s-t|) +
        Real.exp (H.h*|s-t|) * (1-(1-Real.exp (-|s-t|))^(2*H.h))) := by
  rw [aggregateX_cov]
  let u : ℝ := |s-t|
  let x : ℝ := Real.exp (-u)
  have hx : x ∈ Icc 0 1 := ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))⟩
  have hE : Real.exp (H.h*u) * x = Real.exp (-(1-H.h)*u) := by
    unfold x
    rw [← Real.exp_add]
    congr 1
    ring
  have hTail : (∑' n, binomTail H.h n * Real.exp (-fastRate H.h n*u)) =
      Real.exp (H.h*u) * tailPolynomialSum H x := by
    unfold tailPolynomialSum
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    unfold x fastRate
    rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]
    congr 2
    push_cast
    ring
  change (1/2 : ℝ) * Real.exp (-H.h*u) + H.h*Real.exp (-(1-H.h)*u) -
    (∑' n, binomTail H.h n * Real.exp (-fastRate H.h n*u)) =
    (1/2 : ℝ)*(Real.exp (-H.h*u) + Real.exp (H.h*u)*(1-(1-x)^(2*H.h)))
  rw [hTail, ← hE, ← binomialFunction_eq_rpow H hx]
  unfold binomialFunction
  ring

#print axioms binomialFunction_eq_rpow
#print axioms lamperti_covariance_exact

end PositiveHurstFBM
