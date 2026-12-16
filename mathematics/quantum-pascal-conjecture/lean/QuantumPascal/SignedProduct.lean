import QuantumPascal.Pfaff

/-! Signed shifts and the two published formulations of the quantum product rule.
The integer support in the general shifted formula can start below zero. -/

namespace QuantumPascal

private noncomputable def signedTerm (h p s c d r : ℤ) : Laurent :=
  qbinom (p-c+d) (r-c) * qbinom (s-d+c) (r-d) * qbinom (h+r) (p+s)

private theorem signed_ordered (h p s c d : ℤ) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hdc : d ≤ c) (hp' : 0 ≤ p-c+d) :
    qbinom (h+c) p * qbinom (h+d) s =
      ∑ r ∈ Finset.Icc (max c d) (min (p+d) (s+c)), signedTerm h p s c d r := by
  rw [max_eq_left hdc]
  by_cases hd : 0 ≤ h+d
  · have e := qbinom_product_rule (h+d) p s (c-d) hd hp hs (by omega) (by omega)
    have shift :
        ∑ r ∈ Finset.Icc (c-d) (s+(c-d)),
          qbinom (p-(c-d)) (r-(c-d)) * qbinom (s+(c-d)) r *
            qbinom (h+d+r) (p+s) =
        ∑ r ∈ Finset.Icc c (s+c), signedTerm h p s c d r := by
      rw [show Finset.Icc c (s+c) =
          (Finset.Icc (c-d) (s+(c-d))).map (addRightEmbedding d) by
            rw [Finset.map_add_right_Icc]; congr 1 <;> ring, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro r _
      change _ = qbinom (p-c+d) (r+d-c) * qbinom (s-d+c) (r+d-d) *
          qbinom (h+(r+d)) (p+s)
      rw [show p-(c-d) = p-c+d by ring, show r-(c-d) = r+d-c by ring,
        show s+(c-d) = s-d+c by ring, show h+d+r = h+(r+d) by ring, add_sub_cancel_right]
    rw [show h+d+(c-d) = h+c by ring] at e
    rw [e, shift]
    symm
    apply Finset.sum_subset
    · intro r hr; simp only [Finset.mem_Icc, le_min_iff] at *; omega
    · intro r hr hr'
      simp only [Finset.mem_Icc, le_min_iff] at *
      have hz := qbinom_invalid (p-c+d) (r-c) (Or.inr (by omega))
      simp [signedTerm, hz]
  · rw [qbinom_invalid (h+d) s (Or.inr (by omega)), mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    simp only [Finset.mem_Icc, le_min_iff] at hr
    have hz := qbinom_invalid (h+r) (p+s) (Or.inr (by omega))
    simp [signedTerm, hz]

/-- Corollary 4.4 with the entire integer support. The two shifts and the
height may have any sign under zero extension of invalid quantum binomials. -/
theorem qbinom_signed_product (h p s c d : ℤ)
    (hp : 0 ≤ p) (hs : 0 ≤ s) (hp' : 0 ≤ p-c+d) (hs' : 0 ≤ s-d+c) :
    qbinom (h+c) p * qbinom (h+d) s =
      ∑ r ∈ Finset.Icc (max c d) (min (p+d) (s+c)),
        qbinom (p-c+d) (r-c) * qbinom (s-d+c) (r-d) * qbinom (h+r) (p+s) := by
  by_cases hdc : d ≤ c
  · exact signed_ordered h p s c d hp hs hdc hp'
  · rw [mul_comm, signed_ordered h s p d c hs hp (by omega) hs', max_comm d c, min_comm (s+c)]
    apply Finset.sum_congr rfl
    intro r _
    simp only [signedTerm, add_comm s p]
    ring

/-- Gutiérrez–Martínez–Szwej–Wildon Theorem 4.3 at every published parameter,
including the zero cases if the shifted top is negative. The finite bound
`t+e` follows directly from the first coefficient top. -/
theorem quantum_pfaff_saalschutz (m s t e : ℤ)
    (_hm : 0 ≤ m) (hs : 0 ≤ s) (ht : 0 ≤ t) (he : -t ≤ e) (hes : e ≤ s) :
    qbinom m t * qbinom (m+e) s =
      ∑ j ∈ Finset.Icc 0 (t+e),
        qbinom (t+e) j * qbinom (s-e) (s-j) * qbinom (m+j) (s+t) := by
  have h := qbinom_signed_product m t s 0 e ht hs (by omega) (by omega)
  simp only [add_zero, sub_zero] at h
  rw [h]
  trans ∑ j ∈ Finset.Icc (max 0 e) (min (t+e) s),
        qbinom (t+e) j * qbinom (s-e) (s-j) * qbinom (m+j) (s+t)
  · apply Finset.sum_congr rfl
    intro j _
    rw [qbinom_complement (s-e) (j-e), show s-e-(j-e) = s-j by ring, add_comm t s]
  · apply Finset.sum_subset
    · intro j hj; simp only [Finset.mem_Icc, max_le_iff, le_min_iff] at *; omega
    · intro j hj hj'
      simp only [Finset.mem_Icc, max_le_iff, le_min_iff] at *
      have hz := qbinom_invalid (s-e) (s-j) (by omega)
      simp [hz]

/-- The published sum over nonnegative indices is valid if at least one shift
is nonnegative. Terms beyond `s+c` exceed the second coefficient top. -/
theorem qbinom_nonneg_index_product (h p s c d : ℤ)
    (hp : 0 ≤ p) (hs : 0 ≤ s) (hp' : 0 ≤ p-c+d) (hs' : 0 ≤ s-d+c)
    (hsupp : 0 ≤ max c d) :
    qbinom (h+c) p * qbinom (h+d) s =
      ∑ r ∈ Finset.Icc 0 (s+c),
        qbinom (p-c+d) (r-c) * qbinom (s-d+c) (r-d) * qbinom (h+r) (p+s) := by
  rw [qbinom_signed_product h p s c d hp hs hp' hs']
  apply Finset.sum_subset
  · intro r hr; simp only [Finset.mem_Icc, le_min_iff] at *; omega
  · intro r hr hr'
    simp only [Finset.mem_Icc, max_le_iff, le_min_iff] at *
    by_cases hv : r < d
    · simp [qbinom_invalid (s-d+c) (r-d) (Or.inl (by omega))]
    · simp [qbinom_invalid (p-c+d) (r-c) (by omega)]

/-- At h=1,p=s=0,c=d=-1, both left factors have top zero. Their product
is 1 while every term at a nonnegative index vanishes. -/
theorem negative_shift_counterexample :
    qbinom (1+(-1)) 0 * qbinom (1+(-1)) 0 = 1 ∧
    ∀ r : ℤ, 0 ≤ r → qbinom (0-(-1)+(-1)) (r-(-1)) *
      qbinom (0-(-1)+(-1)) (r-(-1)) * qbinom (1+r) (0+0) = 0 := by
  constructor
  · norm_num [qbinom, binomRect]
  · intro r hr
    rw [qbinom_invalid (0-(-1)+(-1)) (r-(-1)) (Or.inr (by omega)), zero_mul, zero_mul]

end QuantumPascal
