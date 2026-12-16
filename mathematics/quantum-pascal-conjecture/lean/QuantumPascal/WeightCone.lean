import QuantumPascal.Binomial

namespace QuantumPascal

open LaurentPolynomial

theorem monomial_mul_apply (k : ℤ) (p : Laurent) (d : ℤ) :
    (T k * p : Laurent) d = p (d-k) := by
  change (AddMonoidAlgebra.single k 1 * p : Laurent) d = _
  rw [AddMonoidAlgebra.single_mul_apply, one_mul]
  congr 1; omega

private theorem coeff_add (p q : Laurent) (d : ℤ) : (p+q : Laurent) d = p d + q d := rfl
private theorem coeff_sub (p q : Laurent) (d : ℤ) : (p-q : Laurent) d = p d - q d := rfl
private theorem coeff_nsmul (n : ℕ) (p : Laurent) (d : ℤ) :
    (n • p : Laurent) d = n • p d := rfl

private theorem reflect_swap (a b : ℕ) (d : ℤ) :
    binomRect a b (-d) = binomRect b a d := by
  induction a generalizing b d with
  | zero =>
    simp only [binomRect_zero_left, binomRect_zero_right]
    change (T 0 : Laurent) (-d) = (T 0 : Laurent) d
    simp only [T_apply, show 0 = -d ↔ 0 = d by omega]
  | succ a ha =>
    induction b generalizing d with
    | zero =>
      simp only [binomRect_zero_left, binomRect_zero_right]
      change (T 0 : Laurent) (-d) = (T 0 : Laurent) d
      simp only [T_apply, show 0 = -d ↔ 0 = d by omega]
    | succ b hb =>
      simp only [binomRect.eq_3]
      simp only [coeff_add, monomial_mul_apply]
      rw [show -d - ((b:ℤ)+1) = -(d - -((b:ℤ)+1)) by omega, ha,
          show -d - -((a:ℤ)+1) = -(d - ((a:ℤ)+1)) by omega, hb, add_comm]

theorem binomRect_reflect (a b : ℕ) (d : ℤ) :
    binomRect a b (-d) = binomRect a b d := by
  rw [reflect_swap, binomRect_symm]

private theorem positive_nsmul {p : Laurent} (hp : Positive p) (n : ℕ) :
    Positive (n • p) := by
  induction n with
  | zero => simpa using positive_zero
  | succ n ih => simpa only [succ_nsmul] using positive_add ih hp

private theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → Laurent) (d : ℤ) :
    (∑ i ∈ s, f i) d = ∑ i ∈ s, f i d := Finsupp.finset_sum_apply _ _ _

/-- Recover a positive character by its finite differences on the nonnegative half-line.
Its multiplicity at highest weight `d` is `p d - p (d+2)`. -/
theorem positive_of_weights (p : Laurent) (_hn : ∀ d : ℤ, 0 ≤ p d)
    (hs : ∀ d : ℤ, p (-d) = p d) (hm : ∀ d : ℤ, d < 0 → p d ≤ p (d+2)) :
    Positive p := by
  classical
  let D : Laurent := T 1 - T (-1)
  let v := D * p
  have hv (d : ℤ) : v d = p (d-1) - p (d+1) := by
    simp only [v, D, sub_mul, coeff_sub, monomial_mul_apply, sub_neg_eq_add]
  have hanti (d : ℤ) : v (-d) = -v d := by
    rw [hv, hv, show -d-1 = -(d+1) by omega, show -d+1 = -(d-1) by omega, hs, hs]
    omega
  have hvpos {d : ℤ} (hd : 0 < d) : 0 ≤ v d := by
    have le := hm (-(d+1)) (by omega)
    rw [show -(d+1)+2 = -(d-1) by omega, hs, hs] at le
    rw [hv]; omega
  have hD : D ≠ 0 := by
    intro h
    have e := congrArg (fun f : Laurent => f 1) (sub_eq_zero.mp h)
    norm_num [T_apply] at e
  let s := v.support.filter (0 < ·)
  let f (d : ℤ) : Laurent := (v d).toNat • chi (d-1).toNat
  suffices p = ∑ d ∈ s, f d by
    rw [this]
    exact positive_sum _ _ (fun d _ => positive_nsmul (positive_chi _) _)
  apply mul_left_cancel₀ hD
  rw [Finset.mul_sum]
  have ht (d : ℤ) (hd : d ∈ s) : D * f d = (v d).toNat • (T d - T (-d)) := by
    have hpos := (Finset.mem_filter.mp hd).2
    change D * ((v d).toNat • chi (d-1).toNat) = _
    rw [mul_smul_comm, show D * chi (d-1).toNat = T d - T (-d) by
      dsimp only [D]; rw [denom_mul_chi, show ((d-1).toNat:ℤ)+1=d by omega]]
  rw [Finset.sum_congr rfl ht]
  change v = _
  ext d
  rw [sum_apply]
  simp only [coeff_nsmul, coeff_sub, T_apply]
  simp only [nsmul_eq_mul]
  have hat (i : ℤ) (hi : i ∈ s) : 0 < i := (Finset.mem_filter.mp hi).2
  by_cases hd : d ∈ s
  · rw [Finset.sum_eq_single_of_mem d hd]
    · simp [show -d ≠ d by have := hat d hd; omega, Int.toNat_of_nonneg (hvpos (hat d hd))]
    · intro i hi hid
      simp [hid, show -i ≠ d by have := hat i hi; have := hat d hd; omega]
  by_cases hneg : -d ∈ s
  · rw [Finset.sum_eq_single_of_mem (-d) hneg]
    · have hpos := hvpos (hat _ hneg)
      rw [hanti] at hpos
      simp [show -d ≠ d by have := hat _ hneg; omega, hanti, max_eq_left hpos]
    · intro i hi hid
      simp [show i ≠ d by have := hat i hi; have := hat _ hneg; omega, show -i ≠ d by omega]
  rw [Finset.sum_eq_zero (fun i hi => by
    simp [show i ≠ d from fun h => hd (h ▸ hi), show -i ≠ d by intro h; apply hneg; convert hi using 1; omega])]
  by_cases hpos : 0 < d
  · apply Finsupp.notMem_support_iff.mp
    intro h; exact hd (Finset.mem_filter.mpr ⟨h, hpos⟩)
  by_cases hzero : d = 0
  · subst d
    have e := hanti 0
    simp only [neg_zero] at e; omega
  · have h : v (-d) = 0 := Finsupp.notMem_support_iff.mp
          (fun hm => hneg (Finset.mem_filter.mpr ⟨hm, by omega⟩))
    rw [hanti] at h; omega

end QuantumPascal
