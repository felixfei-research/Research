import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace BGKScale

noncomputable def schurConstant (a b : ℝ) := 1/(1-a) + b/(1-b)

theorem finite_geom_le (a : ℝ) (h₀ : 0 ≤ a) (h₁ : a < 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, a^k) ≤ 1/(1-a) := by
  have hpos : 0 < 1-a := sub_pos.mpr h₁
  apply (le_div_iff₀ hpos).2
  have he : (∑ k ∈ Finset.range n, a^k) * (1-a) = 1-a^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      ring
  rw [he]
  exact sub_le_self _ (pow_nonneg h₀ _)

/-- Lower and upper offsets occur separately, with the diagonal included
exactly once. Profiles are arbitrary and can overlap at every scale. -/
theorem truncated_mixing_bound (a b M : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (hb₀ : 0 ≤ b) (hb₁ : b < 1) (hM : 0 ≤ M)
    (n m : ℕ) (u v : ℕ → ℝ)
    (hu : ∀ k, u k ≤ M) (hv : ∀ k, v k ≤ M) :
    (∑ k ∈ Finset.range n, a^k * u k) +
      (∑ k ∈ Finset.range m, b^(k+1) * v k) ≤ schurConstant a b * M := by
  have hl : (∑ k ∈ Finset.range n, a^k * u k) ≤ (∑ k ∈ Finset.range n, a^k) * M := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hu k) (pow_nonneg ha₀ _))
  have hr : (∑ k ∈ Finset.range m, b^(k+1) * v k) ≤ (∑ k ∈ Finset.range m, b^(k+1)) * M := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left (hv k) (pow_nonneg hb₀ _))
  have htail : (∑ k ∈ Finset.range m, b^(k+1)) ≤ b/(1-b) := by
    simp_rw [pow_succ]
    rw [← Finset.sum_mul, div_eq_mul_inv]
    simpa [mul_comm] using mul_le_mul_of_nonneg_right
      (finite_geom_le b hb₀ hb₁ m) hb₀
  have hleft := mul_le_mul_of_nonneg_right (finite_geom_le a ha₀ ha₁ n) hM
  have hright := mul_le_mul_of_nonneg_right htail hM
  rw [schurConstant, add_mul]
  exact add_le_add (hl.trans hleft) (hr.trans hright)

/-- The finite offset mixture at actual scale j against an arbitrary
real coefficient profile on the integer scale grid. -/
theorem mixed_scale_row (a b M : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (hb₀ : 0 ≤ b) (hb₁ : b < 1) (hM : 0 ≤ M)
    (j : ℤ) (n m : ℕ) (coeff : ℤ → ℝ)
    (hc : ∀ k, |coeff k| ≤ M) :
    (∑ k ∈ Finset.range n, a^k * |coeff (j + (k : ℤ))|) +
      (∑ k ∈ Finset.range m, b^(k+1) * |coeff (j - (k : ℤ) - 1)|)
        ≤ schurConstant a b * M :=
  truncated_mixing_bound a b M ha₀ ha₁ hb₀ hb₁ hM n m
    (fun k => |coeff (j + (k : ℤ))|) (fun k => |coeff (j - (k : ℤ) - 1)|)
    (fun _ => hc _) (fun _ => hc _)

/-- The finite convolution inequality in a real normed space, assuming
the translated coefficient vectors have their usual common norm bound. -/
theorem truncated_mixing_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b M : ℝ) (ha₀ : 0 ≤ a) (ha₁ : a < 1)
    (hb₀ : 0 ≤ b) (hb₁ : b < 1) (hM : 0 ≤ M)
    (n m : ℕ) (u v : ℕ → E)
    (hu : ∀ k, ‖u k‖ ≤ M) (hv : ∀ k, ‖v k‖ ≤ M) :
    ‖(∑ k ∈ Finset.range n, a^k • u k) +
      (∑ k ∈ Finset.range m, b^(k+1) • v k)‖ ≤ schurConstant a b * M := by
  calc
    _ ≤ ‖∑ k ∈ Finset.range n, a^k • u k‖ +
        ‖∑ k ∈ Finset.range m, b^(k+1) • v k‖ := norm_add_le _ _
    _ ≤ (∑ k ∈ Finset.range n, ‖a^k • u k‖) +
        (∑ k ∈ Finset.range m, ‖b^(k+1) • v k‖) :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ _ := by
      simp_rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha₀ _),
        abs_of_nonneg (pow_nonneg hb₀ _)]
      exact truncated_mixing_bound a b M ha₀ ha₁ hb₀ hb₁ hM n m
        (fun k => ‖u k‖) (fun k => ‖v k‖) hu hv

#print axioms truncated_mixing_norm
#print axioms mixed_scale_row
#print axioms truncated_mixing_bound
end BGKScale
