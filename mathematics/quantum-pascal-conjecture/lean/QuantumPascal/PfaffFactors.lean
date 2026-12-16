import QuantumPascal.Binomial

namespace QuantumPascal

open LaurentPolynomial

/-- Unnormalized centered quantum integer at an arbitrary integer index. -/
noncomputable def sine (n : ℤ) : Laurent := T n - T (-n)

@[simp] theorem sine_zero : sine 0 = 0 := by simp [sine]

theorem sine_ne_zero (n : ℤ) (hn : 0 < n) : sine n ≠ 0 := by
  intro h
  have he := congrArg (fun f : Laurent => f n) (sub_eq_zero.mp h)
  simp only [T_apply, if_true, if_neg (show -n ≠ n by omega)] at he
  omega

theorem sine_nat (n : ℕ) :
    sine n = (T 1 - T (-1)) * qInt n := (qInt_centered n).symm

private theorem qbinom_up_nat (k w : ℕ) :
    qInt (k+1) * qbinom ((k+1:ℕ) + (w:ℤ)) (k+1:ℕ) =
      qInt (k+w+1) * qbinom ((k:ℤ) + w) k := by
  apply mul_right_cancel₀ (mul_ne_zero (qfactorial_ne_zero k) (qfactorial_ne_zero w))
  calc
    _ = qbinom ((k+1:ℕ) + (w:ℤ)) (k+1:ℕ) * (qfactorial (k+1) * qfactorial w) := by
      simp only [qfactorial]; ring
    _ = qfactorial ((k+1)+w) := qbinom_factorial _ _
    _ = qInt (k+w+1) * qfactorial (k+w) := by
      rw [show (k+1)+w = (k+w)+1 by omega, qfactorial, mul_comm]
    _ = _ := by rw [mul_assoc, qbinom_factorial]

private theorem qbinom_right_nat (k w : ℕ) :
    qInt (k+1) * qbinom ((k+1:ℕ) + (w:ℤ)) (k+1:ℕ) =
      qInt (w+1) * qbinom ((k:ℤ) + (w+1:ℕ)) k := by
  apply mul_right_cancel₀ (mul_ne_zero (qfactorial_ne_zero k) (qfactorial_ne_zero w))
  calc
    _ = qbinom ((k+1:ℕ) + (w:ℤ)) (k+1:ℕ) * (qfactorial (k+1) * qfactorial w) := by
      simp only [qfactorial]; ring
    _ = qfactorial ((k+1)+w) := qbinom_factorial _ _
    _ = qbinom ((k:ℤ) + (w+1:ℕ)) k * (qfactorial k * qfactorial (w+1)) := by
      rw [qbinom_factorial, show (k+1)+w = k+(w+1) by omega]
    _ = _ := by simp only [qfactorial]; ring

theorem qbinom_up (n k : ℤ) (hn : 0 ≤ n) :
    sine (k+1) * qbinom (n+1) (k+1) = sine (n+1) * qbinom n k := by
  by_cases hk : k < 0
  · rw [qbinom_invalid n k (Or.inl hk), mul_zero]
    by_cases hz : k+1=0
    · simp [hz]
    · simp [qbinom_invalid (n+1) (k+1) (Or.inl (by omega))]
  by_cases hkn : n < k
  · simp [qbinom_invalid n k (Or.inr hkn), qbinom_invalid (n+1) (k+1) (Or.inr (by omega))]
  obtain ⟨x, rfl⟩ : ∃ x : ℕ, (x : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨w, rfl⟩ : ∃ w : ℕ, (x : ℤ)+w = n := ⟨(n-x).toNat, by omega⟩
  have e := congrArg (fun t : Laurent => (T 1 - T (-1)) * t) (qbinom_up_nat x w)
  simp only [← mul_assoc, ← sine_nat, Nat.cast_add, Nat.cast_one] at e
  convert e using 2; congr 1; omega

theorem qbinom_right (n k : ℤ) (hn : 0 ≤ n) :
    sine (k+1) * qbinom n (k+1) = sine (n-k) * qbinom n k := by
  by_cases hk : k < 0
  · rw [qbinom_invalid n k (Or.inl hk), mul_zero]
    by_cases hz : k+1=0
    · simp [hz]
    · simp [qbinom_invalid n (k+1) (Or.inl (by omega))]
  by_cases hkn : n ≤ k
  · rw [qbinom_invalid n (k+1) (Or.inr (by omega)), mul_zero]
    by_cases he : n=k
    · simp [he]
    · simp [qbinom_invalid n k (Or.inr (by omega))]
  obtain ⟨x, rfl⟩ : ∃ x : ℕ, (x : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨w, rfl⟩ : ∃ w : ℕ, (x : ℤ)+w+1 = n := ⟨(n-x-1).toNat, by omega⟩
  have e := congrArg (fun t : Laurent => (T 1 - T (-1)) * t) (qbinom_right_nat x w)
  simp only [← mul_assoc, ← sine_nat, Nat.cast_add, Nat.cast_one] at e
  convert e using 2 <;> congr 1 <;> omega

/-- Choosing a nested pair of quantum subsets in either order. -/
theorem qbinom_nested (h s c : ℤ) (hh : 0 ≤ h) (hs : 0 ≤ s) (hc : 0 ≤ c) :
    qbinom (h+c) c * qbinom h s = qbinom (s+c) c * qbinom (h+c) (c+s) := by
  by_cases hi : h < s
  · simp [qbinom_invalid h s (Or.inr hi), qbinom_invalid (h+c) (c+s) (Or.inr (by omega))]
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, (i : ℤ) = s := ⟨s.toNat, Int.toNat_of_nonneg hs⟩
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, (j : ℤ) = c := ⟨c.toNat, Int.toNat_of_nonneg hc⟩
  obtain ⟨w, rfl⟩ : ∃ w : ℕ, (i : ℤ)+w = h := ⟨(h-i).toNat, by omega⟩
  let φ := algebraMap Laurent (FractionRing Laurent)
  have hf := IsFractionRing.injective Laurent (FractionRing Laurent)
  apply hf
  change φ (_ * _) = φ (_ * _)
  simp only [map_mul]
  rw [show (i:ℤ)+w+j = (j:ℤ)+(i+w:ℕ) by omega, qbinom_eq_factorial_quotient,
      qbinom_eq_factorial_quotient i w, add_comm (i:ℤ) j, qbinom_eq_factorial_quotient j i,
      show (j:ℤ)+(i+w:ℕ) = (j+i:ℕ)+(w:ℤ) by omega, ← Nat.cast_add j i,
      qbinom_eq_factorial_quotient (j+i) w]
  have hF (k : ℕ) : φ (qfactorial k) ≠ 0 :=
    (map_ne_zero_iff _ hf).2 (qfactorial_ne_zero k)
  change φ (qfactorial (j+(i+w))) / (φ (qfactorial j) * φ (qfactorial (i+w))) *
      (φ (qfactorial (i+w)) / (φ (qfactorial i) * φ (qfactorial w))) =
    φ (qfactorial (j+i)) / (φ (qfactorial j) * φ (qfactorial i)) *
      (φ (qfactorial ((j+i)+w)) / (φ (qfactorial (j+i)) * φ (qfactorial w)))
  rw [Nat.add_assoc j i w]
  field_simp [hF]

end QuantumPascal
