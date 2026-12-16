import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Tactic

/-! The finite additive cone of irreducible SL₂ characters on the diagonal torus. -/

namespace QuantumPascal

open LaurentPolynomial
open scoped BigOperators

abbrev Laurent := LaurentPolynomial ℤ

/-- The weights of the irreducible module of highest weight `d`, each with multiplicity one. -/
noncomputable def chi (d : ℕ) : Laurent :=
  ∑ i ∈ Finset.range (d + 1), T ((d : ℤ) - 2 * (i : ℤ))

@[simp] theorem chi_zero : chi 0 = 1 := by simp [chi]

theorem chi_succ (d : ℕ) : chi (d+1) = T 1 * chi d + T (-((d : ℤ)+1)) := by
  unfold chi
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [← T_add]
    congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

/-- The centered quantum integer identity, cleared of denominators in the Laurent ring. -/
theorem denom_mul_chi (d : ℕ) :
    (T 1 - T (-1)) * chi d = T ((d : ℤ) + 1) - T (-((d : ℤ) + 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [chi_succ,mul_add, mul_left_comm (T 1 - T (-1)), ih]
    simp only [mul_sub, sub_mul, ← T_add, Nat.cast_succ]
    ring_nf

theorem chi_ne_zero (d : ℕ) : chi d ≠ 0 := by
  intro h
  have e := denom_mul_chi d
  rw [h, mul_zero, eq_comm, sub_eq_zero] at e
  have coef := congrArg (fun p : Laurent => p ((d:ℤ)+1)) e
  simp only [T_apply, if_true] at coef
  split at coef <;> omega

private theorem denom_ne_zero : (T 1 - T (-1) : Laurent) ≠ 0 := by
  intro h
  have e := sub_eq_zero.mp h
  have coef := congrArg (fun p : Laurent => p 1) e
  norm_num [T_apply] at coef

/-- Removing the highest summand from a tensor product lowers both highest weights by one. -/
theorem chi_mul_succ_succ (a b : ℕ) :
    chi (a+1) * chi (b+1) = chi a * chi b + chi (a+b+2) := by
  apply mul_left_cancel₀ (mul_ne_zero denom_ne_zero denom_ne_zero)
  set D : Laurent := T 1 - T (-1)
  calc
    D * D * (chi (a+1) * chi (b+1)) = (D*chi (a+1)) * (D*chi (b+1)) := by ring
    _ = (D*chi a) * (D*chi b) + D * (D*chi (a+b+2)) := by
      dsimp only [D]
      simp only [denom_mul_chi]
      simp only [sub_mul, mul_sub, ← T_add, Nat.cast_add, Nat.cast_one,
        Nat.cast_ofNat]
      ring_nf
    _ = D * D * (chi a * chi b + chi (a+b+2)) := by ring

/-- Clebsch–Gordan in order of decreasing highest weight. -/
theorem clebsch_gordan (a b : ℕ) :
    chi a * chi b = ∑ j ∈ Finset.range (min a b + 1), chi (a+b-2*j) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    cases b with
    | zero => simp
    | succ b =>
      have hm : min (a+1) (b+1) = min a b + 1 := by omega
      rw [chi_mul_succ_succ, ih, hm, Finset.sum_range_succ' (fun j => chi (a.succ + b.succ - 2*j))]
      congr 1
      · apply Finset.sum_congr rfl
        intro i _
        congr 1
        omega
      · congr 1; omega

/-- Finite sums of irreducible characters, allowing repetitions and the empty sum. -/
inductive Positive : Laurent → Prop
  | zero : Positive 0
  | cons (d : ℕ) {p : Laurent} : Positive p → Positive (chi d + p)

theorem positive_zero : Positive 0 := Positive.zero

theorem positive_chi (d : ℕ) : Positive (chi d) := by
  simpa using Positive.cons d positive_zero

theorem positive_add {p q : Laurent} (hp : Positive p) (hq : Positive q) :
    Positive (p + q) := by
  induction hp with
  | zero => simpa using hq
  | cons d h ih => simpa [add_assoc] using Positive.cons d ih

theorem positive_sum {ι : Type*} (s : Finset ι) (f : ι → Laurent)
    (h : ∀ i ∈ s, Positive (f i)) : Positive (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using positive_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact positive_add (h i (by simp)) (ih (fun j hj => h j (by simp [hj])))

theorem positive_mul {p q : Laurent} (hp : Positive p) (hq : Positive q) :
    Positive (p * q) := by
  have basic (d : ℕ) : Positive (chi d * q) := by
    induction hq with
    | zero => simpa using positive_zero
    | cons e h ih =>
      rw [mul_add, clebsch_gordan]
      exact positive_add (positive_sum _ _ (fun _ _ => positive_chi _)) ih
  induction hp with
  | zero => simpa using positive_zero
  | cons d h ih =>
    rw [add_mul]
    exact positive_add (basic d) ih

theorem positive_iff_list (p : Laurent) :
    Positive p ↔ ∃ l : List ℕ, (l.map chi).sum = p := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨[], rfl⟩
    | cons d _ ih =>
      obtain ⟨l, rfl⟩ := ih
      exact ⟨d :: l, rfl⟩
  · rintro ⟨l,rfl⟩
    induction l with
    | nil => exact positive_zero
    | cons d l ih => exact Positive.cons d ih

end QuantumPascal
