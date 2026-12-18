import CapStirling
open Set Filter
open scoped Topology
noncomputable section
namespace SphericalCap

theorem fall_eq (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    (n.descFactorial k : ℝ) =
      (n:ℝ)^k * ∏ i ∈ Finset.range k, smallFactor n i := by
  have hc : (∏ _i ∈ Finset.range k, (n:ℝ)) = (n:ℝ)^k := by simp
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, ← hc, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have hin : i ≤ n := (Finset.mem_range.mp hi).le.trans hk
  rw [Nat.cast_sub hin]
  unfold smallFactor
  have h : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

theorem inverse_factorial_eq (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    (((n-k).factorial : ℕ) : ℝ)⁻¹ =
      ((n:ℝ)^k * ∏ i ∈ Finset.range k, smallFactor n i) / (n.factorial:ℝ) := by
  rw [← fall_eq n k hn hk]
  have h : ((n-k).factorial:ℝ) * (n.descFactorial k:ℝ) = (n.factorial:ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  rw [← h]
  have h₁ : ((n-k).factorial:ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h₂ : (n.descFactorial k:ℝ) ≠ 0 := by
    intro hh
    rw [hh,mul_zero] at h
    exact (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) h.symm
  field_simp

theorem inverse_factorial_product_eq (n m : ℕ) (hn : 0 < n) (hm : m ≤ n) :
    (∏ k ∈ Finset.range m, (((n-(k+1)).factorial : ℕ) : ℝ)⁻¹) =
      ((n:ℝ)^(∑ k ∈ Finset.range m, (k+1)) / (n.factorial:ℝ)^m) *
        ∏ k ∈ Finset.range m, ∏ i ∈ Finset.range (k+1), smallFactor n i := by
  calc
    _ = ∏ k ∈ Finset.range m,
       ((n:ℝ)^(k+1) * ∏ i ∈ Finset.range (k+1), smallFactor n i) / (n.factorial:ℝ) := by
      refine Finset.prod_congr rfl fun k hk => inverse_factorial_eq n (k+1) hn ?_
      exact (Finset.mem_range.mp hk).trans_le hm
    _ = _ := by
      rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← Finset.prod_pow_eq_pow_sum]
      ring

#print axioms fall_eq
#print axioms inverse_factorial_product_eq
end SphericalCap
