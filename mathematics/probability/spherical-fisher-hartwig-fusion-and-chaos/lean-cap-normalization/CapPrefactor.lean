import CapReindex
open Filter Real
open scoped Topology
noncomputable section
namespace SphericalCap

def finiteIntegerFactor (m n : ℕ) (b : ℝ) : ℝ :=
  exp (-(m:ℝ)*n-b*m) * (n.descFactorial m : ℝ)^(n-m) *
    ∏ k ∈ Finset.range m, (k.factorial:ℝ) / ((n-(k+1)).factorial:ℝ)

theorem range_succ_sum_real (m : ℕ) :
    (∑ k ∈ Finset.range m, ((k+1:ℕ):ℝ)) = (m:ℝ)*((m:ℝ)+1)/2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem stirling_exp_exact (n : ℕ) (hn : 0 < n) :
    (sqrt 2 * Stirling.stirlingSeq n)⁻¹ =
      (n:ℝ)^((n:ℝ)+1/2) / exp n / (n.factorial:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold Stirling.stirlingSeq
  rw [sqrt_mul (by norm_num : (0:ℝ)≤2), sqrt_eq_rpow, rpow_add hp,
    rpow_natCast, div_pow, ← Real.exp_nat_mul, mul_one]
  have hp' : (n:ℝ)^(1/2:ℝ) ≠ 0 := (rpow_pos_of_pos hp _).ne'
  have hF : (n.factorial:ℝ) ≠ 0 := by positivity
  have hN : (n:ℝ)^n ≠ 0 := by positivity
  have hs : (sqrt 2:ℝ) ≠ 0 := (sqrt_pos_of_pos (by norm_num)).ne'
  field_simp [hp', hF, hN, hs, (exp_pos (n:ℝ)).ne']
  <;> simp [sqrt_eq_rpow]

theorem integerFactor_eq (m n : ℕ) (b : ℝ) (hn : 0 < n) (hm : m ≤ n) :
    (n:ℝ)^((m:ℝ)^2/2) * finiteIntegerFactor m n b =
      normalizedStirlingBlock m b n * ∏ k ∈ Finset.range m, (k.factorial:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold finiteIntegerFactor normalizedStirlingBlock
  have hr : (∏ k ∈ Finset.range m, (k.factorial:ℝ) / ((n-(k+1)).factorial:ℝ)) =
      (∏ k ∈ Finset.range m, (k.factorial:ℝ)) *
      ∏ k ∈ Finset.range m, (((n-(k+1)).factorial:ℕ):ℝ)⁻¹ := by
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib]
  rw [hr, inverse_factorial_product_eq n m hn hm, stirling_exp_exact n hn,
    fall_eq n m hn hm, mul_pow, ← pow_mul, ← Finset.prod_pow, div_pow, div_pow,
    ← exp_nat_mul]
  rw [← rpow_natCast (n:ℝ) (m*(n-m)),
    ← rpow_natCast (n:ℝ) (∑ k ∈ Finset.range m, (k+1)),
    ← rpow_natCast ((n:ℝ)^((n:ℝ)+1/2)) m, ← rpow_mul hp.le]
  have hexp : exp (-(m:ℝ)*n-b*m) =
      exp (-b*m) / exp ((m:ℝ)*n) := by rw [← exp_sub]; congr 1; ring
  rw [hexp]
  have hpow :
      (n:ℝ)^((m:ℝ)^2/2) *
      ((n:ℝ)^((m*(n-m):ℕ):ℝ) * (n:ℝ)^((∑ k ∈ Finset.range m, (k+1):ℕ):ℝ)) =
      (n:ℝ)^(((n:ℝ)+1/2)*(m:ℝ)) := by
    rw [← rpow_add hp, ← rpow_add hp]
    congr 1
    simp only [Nat.cast_mul, Nat.cast_sub hm, Nat.cast_sum]
    rw [range_succ_sum_real]
    ring
  rw [show ∀ (x y : ℝ), exp ((x:ℝ)*y) = exp (y*x) by intros; rw [mul_comm]]
  have hF : (n.factorial:ℝ)^m ≠ 0 := by positivity
  have hE : exp ((n:ℝ)*m) ≠ 0 := (exp_pos _).ne'
  field_simp [hF, hE]
  linear_combination (norm := ring)
    (∏ k ∈ Finset.range m, ∏ i ∈ Finset.range (k+1), smallFactor n i) *
    (∏ i ∈ Finset.range m, smallFactor n i ^ (n-m)) * hpow

#print axioms integerFactor_eq
end SphericalCap
