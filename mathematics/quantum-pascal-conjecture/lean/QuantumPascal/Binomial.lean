import QuantumPascal.Characters
import Mathlib.RingTheory.Localization.FractionRing

/-! Centered Gaussian binomials in the integral Laurent polynomial ring.
The factorial identity characterizes the two-dimensional Pascal recurrence
without division. All invalid entries are extended by zero. -/

namespace QuantumPascal
open LaurentPolynomial

noncomputable def qInt (n : ℕ) : LaurentPolynomial ℤ :=
  ∑ i ∈ Finset.range n, T ((n : ℤ) - 1 - 2 * (i : ℤ))

theorem qInt_add (a b : ℕ) :
    qInt (a + b) = T (b : ℤ) * qInt a + T (-(a : ℤ)) * qInt b := by
  simp only [qInt, Finset.sum_range_add, Finset.mul_sum, ← T_add]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> congr 1 <;> push_cast <;> ring

@[simp] theorem qInt_zero : qInt 0 = 0 := by simp [qInt]

@[simp] theorem qInt_succ (d : ℕ) : qInt (d+1) = chi d := by
  simp [qInt, chi]

theorem qInt_succ_ne_zero (n : ℕ) : qInt (n+1) ≠ 0 := by
  rw [qInt_succ]
  exact chi_ne_zero n

theorem qInt_centered (n : ℕ) :
    (T 1 - T (-1)) * qInt n = T (n : ℤ) - T (-(n : ℤ)) := by
  cases n with
  | zero => simp
  | succ n => simpa only [qInt_succ, Nat.cast_succ] using denom_mul_chi n

noncomputable def qfactorial : ℕ → LaurentPolynomial ℤ
  | 0 => 1
  | n+1 => qfactorial n * qInt (n+1)

theorem qfactorial_ne_zero (n : ℕ) : qfactorial n ≠ 0 := by
  induction n with
  | zero => simp [qfactorial]
  | succ n ih => exact mul_ne_zero ih (qInt_succ_ne_zero n)

/-- Centered q-Pascal recurrence in the two sides of a rectangle. -/
noncomputable def binomRect : ℕ → ℕ → LaurentPolynomial ℤ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | a + 1, b + 1 =>
      T ((b : ℤ) + 1) * binomRect a (b+1) +
      T (-((a : ℤ) + 1)) * binomRect (a+1) b

@[simp] theorem binomRect_zero_left (b : ℕ) : binomRect 0 b = 1 := by rw [binomRect]
@[simp] theorem binomRect_zero_right (a : ℕ) : binomRect a 0 = 1 := by
  cases a <;> rw [binomRect]

theorem binomRect_factorial (a b : ℕ) :
    binomRect a b * (qfactorial a * qfactorial b) = qfactorial (a+b) := by
  induction a generalizing b with
  | zero => simp [qfactorial]
  | succ a ha =>
    induction b with
    | zero => simp [qfactorial]
    | succ b hb =>
      rw [binomRect]
      calc
        _ = T ((b : ℤ) + 1) * (binomRect a (b+1) * (qfactorial a * qfactorial (b+1))) *
              qInt (a+1) + T (-((a : ℤ) + 1)) *
              (binomRect (a+1) b * (qfactorial (a+1) * qfactorial b)) * qInt (b+1) := by
                simp only [qfactorial]; ring
        _ = qfactorial (a+b+1) *
              (T ((b:ℤ) + 1) * qInt (a+1) + T (-((a:ℤ) + 1)) * qInt (b+1)) := by
                rw [ha, hb]; simp only [show a + (b+1) = a+b+1 by omega,
                  show a.succ + b = a+b+1 by omega]; ring
        _ = qfactorial (a.succ+b.succ) := by
                rw [show (T ((b:ℤ) + 1) * qInt (a+1) + T (-((a:ℤ) + 1)) * qInt (b+1)) =
                    qInt ((a+1)+(b+1)) by simpa using (qInt_add (a+1) (b+1)).symm]
                rw [show a.succ + b.succ = (a+b+1)+1 by omega]
                rfl

theorem binomRect_symm (a b : ℕ) : binomRect a b = binomRect b a := by
  apply mul_right_cancel₀ (mul_ne_zero (qfactorial_ne_zero a) (qfactorial_ne_zero b))
  rw [binomRect_factorial, mul_comm (qfactorial a), binomRect_factorial, Nat.add_comm]

/-- The integer-domain quantum Pascal triangle, including the zero extension. -/
noncomputable def qbinom (n k : ℤ) : LaurentPolynomial ℤ :=
  if 0 ≤ k ∧ k ≤ n then binomRect k.toNat (n-k).toNat else 0

theorem qbinom_invalid (n k : ℤ) (h : k < 0 ∨ n < k) : qbinom n k = 0 := by
  simp [qbinom, show ¬(0 ≤ k ∧ k ≤ n) by omega]

theorem qbinom_complement (n k : ℤ) : qbinom n k = qbinom n (n-k) := by
  by_cases h : 0 ≤ k ∧ k ≤ n
  · have hc : 0 ≤ n-k ∧ n-k ≤ n := by omega
    simp only [qbinom, if_pos h, if_pos hc, sub_sub_cancel]
    exact binomRect_symm _ _
  · rw [qbinom_invalid _ _ (by omega), qbinom_invalid _ _ (by omega)]

theorem qbinom_factorial (k w : ℕ) :
    qbinom ((k:ℤ)+w) k * (qfactorial k * qfactorial w) = qfactorial (k+w) := by
  simp [qbinom, binomRect_factorial]

@[simp] theorem qbinom_lower_zero {n : ℤ} (hn : 0 ≤ n) : qbinom n 0 = 1 := by
  simp [qbinom, hn]

@[simp] theorem qbinom_diagonal {n : ℤ} (hn : 0 ≤ n) : qbinom n n = 1 := by
  rw [qbinom_complement n n, sub_self, qbinom_lower_zero hn]

theorem qbinom_ne_zero (n k : ℤ) (hk : 0 ≤ k) (hkn : k ≤ n) : qbinom n k ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x : ℕ, (x : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ, (y : ℤ) = n - k := ⟨(n-k).toNat, Int.toNat_of_nonneg (by omega)⟩
  intro h
  have hz := qbinom_factorial x y
  rw [show (x:ℤ)+y = n by omega, hx, h, zero_mul] at hz
  exact qfactorial_ne_zero _ hz.symm

/-- The quotient used in the paper, taken in the fraction field of integral
Laurent polynomials. -/
theorem qbinom_eq_factorial_quotient (k w : ℕ) :
    let φ := algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
    φ (qbinom ((k:ℤ)+w) k) = φ (qfactorial (k+w)) / (φ (qfactorial k) * φ (qfactorial w)) := by
  dsimp only
  have hf := IsFractionRing.injective (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
  apply (eq_div_iff _).2
  · simpa only [map_mul] using congrArg
      (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))) (qbinom_factorial k w)
  · exact mul_ne_zero ((map_ne_zero_iff _ hf).2 (qfactorial_ne_zero k))
        ((map_ne_zero_iff _ hf).2 (qfactorial_ne_zero w))

end QuantumPascal
