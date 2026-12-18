import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace LLLCharge
noncomputable section

def root (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n+1))

theorem root_primitive (n : ℕ) : IsPrimitiveRoot (root n) (n+1) := by
  simpa [root, Nat.cast_add, Nat.cast_one] using
    Complex.isPrimitiveRoot_exp (n+1) (Nat.succ_ne_zero n)

def char {n : ℕ} (i : Fin (n+1)) : ℂ := root n ^ i.val

theorem char_add {n : ℕ} (i j : Fin (n+1)) :
    char (i+j) = char i * char j := by
  unfold char
  rw [← pow_add]
  change root n ^ ((i.val+j.val)%(n+1)) = root n ^ (i.val+j.val)
  nth_rw 2 [← Nat.mod_add_div (i.val+j.val) (n+1)]
  rw [pow_add, pow_mul, (root_primitive n).pow_eq_one, one_pow, mul_one]

theorem char_injective {n : ℕ} : Function.Injective (@char n) := by
  intro i j h
  exact Fin.ext ((root_primitive n).pow_inj i.isLt j.isLt h)

theorem char_zero {n : ℕ} : char (0 : Fin (n+1)) = 1 := by simp [char]

theorem char_mul_neg {n : ℕ} (i : Fin (n+1)) : char i * char (-i) = 1 := by
  rw [← char_add, add_neg_cancel, char_zero]

/-- Sum over clock powers kills every off-diagonal matrix entry. -/
theorem clock_sum {n : ℕ} (i : Fin (n+1)) :
    (∑ j : Fin (n+1), char i ^ j.val) = if i=0 then (n+1 : ℂ) else 0 := by
  classical
  by_cases hi : i=0
  · simp [hi,char_zero]
  · have hne : char i ≠ 1 := by
      intro H
      apply hi
      apply char_injective
      simpa only [char_zero] using H
    have hp : char i ^ (n+1) = 1 := by
      rw [char, ← pow_mul, mul_comm, pow_mul, (root_primitive n).pow_eq_one, one_pow]
    rw [if_neg hi, Fin.sum_univ_eq_sum_range]
    have E := geom_sum_mul (char i) (n+1)
    rw [hp, sub_self] at E
    exact (mul_eq_zero.mp E).resolve_right (sub_ne_zero.mpr hne)

end
end LLLCharge

namespace LLLCharge
open scoped BigOperators
noncomputable section

def shifted {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (j k : Fin (n+1)) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun l r => char (l-r) ^ j.val * A (l+k) (r+k)

theorem exact_magnetic_twirl {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (l r : Fin (n+1)) :
    (∑ k : Fin (n+1), ∑ j : Fin (n+1), shifted A j k l r) =
      if l=r then (n+1 : ℂ) * ∑ i, A i i else 0 := by
  classical
  simp only [shifted, ← Finset.sum_mul, clock_sum]
  by_cases hlr : l=r
  · subst r
    simp only [sub_self, if_true, ← Finset.mul_sum]
    congr 1
    exact Equiv.sum_comp (Equiv.addLeft l) (fun i => A i i)
  · have hd : l-r ≠ 0 := sub_ne_zero.mpr hlr
    simp [hlr,hd]

def magneticWeyl {n : ℕ} (j k : Fin (n+1)) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun l r => if r=l+k then char l ^ j.val else 0

theorem magneticWeyl_mul_apply {n : ℕ} (j k : Fin (n+1))
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (l r : Fin (n+1)) :
    (magneticWeyl j k * A) l r = char l ^ j.val * A (l+k) r := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (l+k)]
  · simp [magneticWeyl]
  · intro i _ hi
    simp [magneticWeyl,hi]
  · simp

def magneticWeylInverse {n : ℕ} (j k : Fin (n+1)) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  fun l r => if l=r+k then char (-r) ^ j.val else 0

theorem actual_matrix_conjugation {n : ℕ} (j k : Fin (n+1))
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (l r : Fin (n+1)) :
    (magneticWeyl j k * A * magneticWeylInverse j k) l r = shifted A j k l r := by
  classical
  rw [Matrix.mul_apply, Finset.sum_eq_single (r+k)]
  · rw [magneticWeyl_mul_apply]
    simp only [magneticWeylInverse, if_true, shifted, sub_eq_add_neg, char_add, mul_pow]
    ring
  · intro i _ hi
    simp [magneticWeylInverse,hi]
  · simp

#print axioms exact_magnetic_twirl
#print axioms actual_matrix_conjugation
end
end LLLCharge
