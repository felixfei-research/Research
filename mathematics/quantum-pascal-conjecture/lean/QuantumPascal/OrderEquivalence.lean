import QuantumPascal.WeightCone

/-! The character order in Definition 3.1(3) of Gutiérrez–Krattenthaler has rational
scalars. For integral Laurent polynomials, its nonnegative rational multiplicities
are forced to be natural numbers. -/

namespace QuantumPascal

open LaurentPolynomial

/-- Equality after the coefficient embedding ℤ → ℚ, written at each Laurent exponent. -/
def RationalCharacterPositive (p : Laurent) : Prop :=
  ∃ (s : Finset ℕ) (c : ℕ → ℚ), (∀ k ∈ s, 0 ≤ c k) ∧
    ∀ d : ℤ, (p d : ℚ) = ∑ k ∈ s, c k * (chi k d : ℚ)

private theorem sum_coeff {ι : Type*} (s : Finset ι) (f : ι → Laurent) (d : ℤ) :
    (∑ k ∈ s, f k) d = ∑ k ∈ s, f k d := Finsupp.finset_sum_apply _ _ _

private theorem scaled_coeff (n : ℕ) (f : Laurent) (d : ℤ) :
    (n • f : Laurent) d = n • f d := rfl

private theorem sub_coeff (p q : Laurent) (d : ℤ) : (p-q : Laurent) d = p d - q d := rfl

/-- A step-two finite difference extracts a single highest weight. -/
theorem chi_weight_difference (k j : ℕ) :
    chi k (j:ℤ) - chi k ((j:ℤ)+2) = if k=j then 1 else 0 := by
  have e := congrArg (fun f : Laurent => f ((j:ℤ)+1)) (denom_mul_chi k)
  simp only [sub_mul, sub_coeff, monomial_mul_apply, T_apply,
    show (j:ℤ)+1-1 = j by omega, show (j:ℤ)+1- -1 = (j:ℤ)+2 by omega,
    if_neg (show -((k:ℤ)+1) ≠ (j:ℤ)+1 by omega), sub_zero] at e
  simpa only [show ((k:ℤ)+1 = (j:ℤ)+1) ↔ k=j by omega] using e

theorem rational_multiplicity {p : Laurent} {s : Finset ℕ} {c : ℕ → ℚ}
    (hexp : ∀ d : ℤ, (p d : ℚ) = ∑ k ∈ s, c k * (chi k d : ℚ))
    {j : ℕ} (hj : j ∈ s) :
    c j = ((p (j:ℤ) - p ((j:ℤ)+2) : ℤ) : ℚ) := by
  rw [Int.cast_sub, hexp, hexp, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, ← Int.cast_sub, chi_weight_difference]
  simp [mul_ite, hj]

theorem positive_iff_rationalCharacterPositive (p : Laurent) :
    Positive p ↔ RationalCharacterPositive p := by
  constructor
  · intro hp
    obtain ⟨l, hl⟩ := (positive_iff_list p).mp hp
    refine ⟨l.toFinset, (fun k => l.count k), fun k _ => Nat.cast_nonneg _, ?_⟩
    intro d
    rw [← hl, Finset.sum_list_map_count, sum_coeff]
    simp only [scaled_coeff]
    simp only [nsmul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  · rintro ⟨s,c,hc,he⟩
    let count (j : ℕ) := (p (j:ℤ)-p ((j:ℤ)+2)).toNat
    have eqc (j : ℕ) (hj : j ∈ s) : c j = (count j : ℚ) := by
      have e := rational_multiplicity he hj
      have h := hc _ hj
      rw [e] at h ⊢
      have h' : 0 ≤ p (j:ℤ) - p ((j:ℤ)+2) := by exact_mod_cast h
      exact_mod_cast (Int.toNat_of_nonneg h').symm
    have hp : p = ∑ j ∈ s, count j • chi j := by
      ext d
      rw [sum_coeff]
      apply Int.cast_injective (α := ℚ)
      rw [he, Int.cast_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [eqc _ hj, scaled_coeff, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    rw [hp]
    apply positive_sum
    intro j _
    induction count j with
    | zero => simpa using positive_zero
    | succ n ih => simpa only [succ_nsmul] using positive_add ih (positive_chi j)

end QuantumPascal
