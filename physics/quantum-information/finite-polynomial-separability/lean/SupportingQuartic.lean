import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace ChenDokovic

def q (x : ℝ) : ℝ := x ^ 2 - 1
def H (x y z : ℝ) : ℝ := (1 + x) * (1 + y) * (1 + z) * (x + y + z - 1)
def supportingQuartic (t x y z : ℝ) : ℝ :=
  H x y z + q x * q y + (q y - t * q x) ^ 2

theorem factorization (x y z : ℝ) :
    H x y z + q x * q y = (1+x)*(1+y)*(x+z)*(y+z) := by
  unfold H q
  ring

private theorem same_large (x z : ℝ) (hx : 1 ≤ x ^ 2) (hz : z ^ 2 ≤ 1) :
    0 ≤ (1 + x) * (x + z) := by
  have hz' : -1 ≤ z ∧ z ≤ 1 := by
    constructor <;> nlinarith
  by_cases h : x ≤ -1
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h' : 1 ≤ x := by
      by_contra! h'
      have := mul_pos (sub_pos.mpr h') (show 0 < 1 + x by linarith)
      nlinarith
    exact mul_nonneg (by linarith) (by linarith)

private theorem same_small (x y z : ℝ) (hx : x ^ 2 ≤ 1) (hy : y ^ 2 ≤ 1)
    (hz : 1 ≤ z ^ 2) : 0 ≤ (1+x)*(1+y)*(x+z)*(y+z) := by
  have hprod : 0 ≤ (x + z) * (y + z) := by
    by_cases h : z ≤ -1
    · exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by nlinarith)
    · have h' : 1 ≤ z := by
        by_contra! h'
        have := mul_pos (sub_pos.mpr h') (show 0 < 1 + z by linarith)
        nlinarith
      exact mul_nonneg (by nlinarith) (by nlinarith)
  have hxy : 0 ≤ (1+x)*(1+y) := mul_nonneg (by nlinarith) (by nlinarith)
  rw [mul_assoc ((1+x)*(1+y))]
  exact mul_nonneg hxy hprod

private theorem same_pair (x y z : ℝ) (hs : x^2+y^2+z^2=3)
    (h : (0 ≤ q x ∧ 0 ≤ q y) ∨ (q x ≤ 0 ∧ q y ≤ 0)) :
    0 ≤ H x y z + q x * q y := by
  rw [factorization]
  unfold q at h
  rcases h with h|h
  · have hx := same_large x z (by linarith [h.1]) (by linarith [h.1,h.2])
    have hy := same_large y z (by linarith [h.2]) (by linarith [h.1,h.2])
    convert mul_nonneg hx hy using 1; ring
  · exact same_small x y z (by linarith [h.1]) (by linarith [h.2])
      (by linarith [h.1,h.2])

private theorem swapped (x y z : ℝ) : H x y z = H x z y := by unfold H; ring
private theorem rotated (x y z : ℝ) : H x y z = H y z x := by unfold H; ring

/-- Nonnegativity on the sphere of the exact quartic in equation (6). -/
theorem supportingQuartic_nonneg (t x y z : ℝ) (ht : 1 ≤ t)
    (hs : x^2+y^2+z^2=3) : 0 ≤ supportingQuartic t x y z := by
  have hq : q x + q y + q z = 0 := by unfold q; linarith
  unfold supportingQuartic
  by_cases hsPair : (0 ≤ q x ∧ 0 ≤ q y) ∨ (q x ≤ 0 ∧ q y ≤ 0)
  · exact add_nonneg (same_pair x y z hs hsPair) (sq_nonneg _)
  · have hOpp : (0 ≤ q x ∧ q y ≤ 0) ∨ (q x ≤ 0 ∧ 0 ≤ q y) := by
      rcases le_total 0 (q x) with h|h <;> rcases le_total 0 (q y) with j|j
      · exact False.elim (hsPair (Or.inl ⟨h,j⟩))
      · exact Or.inl ⟨h,j⟩
      · exact Or.inr ⟨h,j⟩
      · exact False.elim (hsPair (Or.inr ⟨h,j⟩))
    have hSquare : (q x)^2 ≤ (q y - t*q x)^2 ∧ (q y)^2 ≤ (q y - t*q x)^2 := by
      have hts := sub_nonneg.mpr ht
      rcases hOpp with h|h
      · have htX := mul_nonneg hts h.1
        have A : 0 ≤ t*q x-q y := by linarith
        exact ⟨(sq_le_sq₀ h.1 A).2 (by linarith) |>.trans_eq (by ring),
          calc (q y)^2 = (-q y)^2 := by ring
               _ ≤ (t*q x-q y)^2 := (sq_le_sq₀ (by linarith [h.2]) A).2 (by linarith [h.1])
               _ = (q y-t*q x)^2 := by ring⟩
      · have htX := mul_nonpos_of_nonneg_of_nonpos hts h.1
        have A : 0 ≤ q y-t*q x := by linarith
        exact ⟨calc (q x)^2 = (-q x)^2 := by ring
                    _ ≤ (q y-t*q x)^2 := (sq_le_sq₀ (by linarith [h.1]) A).2 (by linarith [h.2]),
          (sq_le_sq₀ h.2 A).2 (by linarith [h.1])⟩
    have hThird : ((0 ≤ q x ∧ 0 ≤ q z) ∨ (q x ≤ 0 ∧ q z ≤ 0)) ∨
        ((0 ≤ q y ∧ 0 ≤ q z) ∨ (q y ≤ 0 ∧ q z ≤ 0)) := by
      rcases hOpp with h|h <;> rcases le_total 0 (q z) with j|j
      · exact Or.inl (Or.inl ⟨h.1,j⟩)
      · exact Or.inr (Or.inr ⟨h.2,j⟩)
      · exact Or.inr (Or.inl ⟨h.2,j⟩)
      · exact Or.inl (Or.inr ⟨h.1,j⟩)
    rcases hThird with h|h
    · have h1 := same_pair x z y (by linarith) h
      rw [← swapped] at h1
      rw [show q z = -q x-q y by linarith] at h1
      nlinarith [sq_nonneg (q x+q y), hSquare.2]
    · have h1 := same_pair y z x (by linarith) h
      rw [← rotated] at h1
      rw [show q z = -q x-q y by linarith] at h1
      nlinarith [sq_nonneg (q x+q y), hSquare.1]

#print axioms supportingQuartic_nonneg
end ChenDokovic

namespace ChenDokovic
open Polynomial

/-- A single choice of parameter can avoid the roots of an entire finite list. -/
theorem avoid_all_roots {ι : Type*} [Finite ι] (A : ι → ℝ[X])
    (hA : ∀ i, A i ≠ 0) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Set.Ioo a b, ∀ i, (A i).eval t ≠ 0 := by
  classical
  have hf : (⋃ i, {t | IsRoot (A i) t}).Finite :=
    Set.finite_iUnion (fun i => finite_setOf_isRoot (hA i))
  have hi : (Set.Ioo a b).Infinite := Set.Ioo_infinite hab
  obtain ⟨t, ht, hnot⟩ := hi.exists_notMem_finite hf
  refine ⟨t, ht, fun i h => hnot ?_⟩
  exact Set.mem_iUnion.mpr ⟨i, h⟩

/--
Finite-test contradiction after extracting the innermost leading coefficients:
if both signs agree with membership on one open interval, a sign cannot be
distinguished on a second interval at a parameter away from the roots.
-/
theorem finite_parity_obstruction {ι : Type*} [Finite ι] (A : ι → ℝ[X])
    (hA : ∀ i, A i ≠ 0) (c : ι → ℕ)
    (hleft : ∀ t ∈ Set.Ioo (-1 : ℝ) 0, (∀ i, (A i).eval t ≠ 0) → ∀ i,
      0 ≤ (A i).eval t ∧ 0 ≤ (-1 : ℝ)^c i * (A i).eval t)
    (hright : ∀ t ∈ Set.Ioo (1 : ℝ) 2, (∀ i, (A i).eval t ≠ 0) →
      (∀ i, 0 ≤ (A i).eval t) ∧ ∃ i, (-1 : ℝ)^c i * (A i).eval t < 0) :
    False := by
  obtain ⟨t, ht, hroot⟩ := avoid_all_roots A hA (show (-1 : ℝ) < 0 by norm_num)
  have hsign (i : ι) : (-1 : ℝ)^c i = 1 := by
    rcases (Nat.even_or_odd (c i)) with he | ho
    · exact he.neg_one_pow
    · have hp : 0 < (A i).eval t := lt_of_le_of_ne (hleft t ht hroot i).1 (Ne.symm (hroot i))
      have h := (hleft t ht hroot i).2
      rw [ho.neg_one_pow] at h
      linarith
  obtain ⟨u, hu, huroot⟩ := avoid_all_roots A hA (show (1 : ℝ) < 2 by norm_num)
  have h := hright u hu huroot
  obtain ⟨i, hi⟩ := h.2
  rw [hsign i, one_mul] at hi
  exact not_lt_of_ge (h.1 i) hi

#print axioms avoid_all_roots
#print axioms finite_parity_obstruction
end ChenDokovic
