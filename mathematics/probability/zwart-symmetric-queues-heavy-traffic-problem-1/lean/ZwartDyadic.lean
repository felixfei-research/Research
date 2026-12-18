import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace ZwartDyadic

noncomputable def K (r : ℝ) (j : ℕ) := r * (1/2)^j

noncomputable def counted (r x : ℝ) (j : ℕ) := if K r (j+1) < x then K r (j+1) else 0

noncomputable def cutSum (r x : ℝ) (J : ℕ) :=
  ∑ j ∈ Finset.range J, counted r x j

theorem K_next (r : ℝ) (j : ℕ) : K r (j+1) = K r j / 2 := by
  simp [K, pow_succ, div_eq_mul_inv, mul_assoc]

theorem K_nonneg {r : ℝ} (hr : 0 ≤ r) (j : ℕ) : 0 ≤ K r j :=
  mul_nonneg hr (pow_nonneg (by norm_num) _)

theorem counted_nonneg {r : ℝ} (hr : 0 ≤ r) (x : ℝ) (j : ℕ) :
    0 ≤ counted r x j := by
  unfold counted
  split
  · exact K_nonneg hr _
  · exact le_rfl

theorem cutSum_succ (r x : ℝ) (J : ℕ) :
    cutSum r x (J+1) = cutSum r x J + counted r x J :=
  Finset.sum_range_succ _ _

theorem tail_point {r x : ℝ} (hr : 0 ≤ r) (hx : x ≤ r) (J : ℕ)
    (h : K r J < x) : x ≤ 2 * cutSum r x J := by
  induction J with
  | zero => simp [K] at h; exact (not_lt_of_ge hx h).elim
  | succ J ih =>
    rw [cutSum_succ]
    by_cases hp : K r J < x
    · linarith [ih hp, counted_nonneg hr x J]
    · simp only [counted, if_pos h]
      rw [K_next]
      have hn : 0 ≤ cutSum r x J :=
        Finset.sum_nonneg fun j _ => counted_nonneg hr x j
      linarith

theorem cutSum_upper {r x : ℝ} (hr : 0 ≤ r) (J : ℕ) :
    cutSum r x J ≤ if K r J < x then 2*x - K r J else 0 := by
  induction J with
  | zero =>
    simp only [cutSum, Finset.range_zero, Finset.sum_empty]
    split
    · rename_i h
      simp only [K, pow_zero, mul_one] at h ⊢
      linarith
    · exact le_rfl
  | succ J ih =>
    rw [cutSum_succ]
    have hn := K_nonneg hr J
    have hk := K_next r J
    by_cases h : K r (J + 1) < x
    · simp only [if_pos h, counted]
      by_cases hp : K r J < x
      · simp only [if_pos hp] at ih
        linarith
      · simp only [if_neg hp] at ih
        linarith
    · simp only [if_neg h, counted, add_zero]
      have hp : ¬ K r J < x := by
        intro hh
        apply h
        linarith
      simpa only [if_neg hp] using ih

theorem tail_geometric {r x : ℝ} (hr : 0 ≤ r) (J : ℕ) :
    cutSum r x J ≤ if K r J < x then 2*x else 0 := by
  have h := cutSum_upper (x := x) hr J
  split
  · rename_i hp
    rw [if_pos hp] at h
    linarith [K_nonneg hr J]
  · rename_i hp
    rwa [if_neg hp] at h

theorem queue_tail {ι : Type*} [Fintype ι] (R : ι → ℝ)
    {r b : ℝ} (hr : 0 ≤ r) (hR : ∀ i, R i ≤ r)
    (J : ℕ) (hJ : K r J ≤ b) :
    (∑ i, if b < R i then R i else 0) ≤
        ∑ j ∈ Finset.range J, (2*K r (j+1)) *
          (∑ i, if K r (j+1) < R i then (1:ℝ) else 0) := by
  calc
    _ ≤ ∑ i, 2 * cutSum r (R i) J := Finset.sum_le_sum (fun i _ => by
      split
      · rename_i hi
        exact tail_point hr (hR i) J (hJ.trans_lt hi)
      · have hn : 0 ≤ cutSum r (R i) J :=
          Finset.sum_nonneg fun j _ => counted_nonneg hr (R i) j
        linarith)
    _ = _ := by
      simp only [cutSum, Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1
      ext j
      apply Finset.sum_congr rfl
      intro i _
      unfold counted
      split <;> simp

#print axioms queue_tail
#print axioms tail_geometric
end ZwartDyadic
