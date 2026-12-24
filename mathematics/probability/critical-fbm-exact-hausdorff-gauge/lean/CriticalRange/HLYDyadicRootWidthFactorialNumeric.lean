import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Exact normalized width and factorial profile of the critical ladder

This is the deterministic numerical part of the beta-sensitive lower
moment. The nonzero root contributes one separate factor at generation
zero; generation k contributes exactly 2^k factors and its permutation
factorial. No moment or Gaussian independence is assumed here.
-/

open scoped BigOperators

namespace CriticalRange
noncomputable section

private theorem hly_dyadic_profile_count (p : ℕ) :
    1 + (∑ k ∈ Finset.range p, (2 : ℕ)^k) = 2^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ,pow_succ]
    omega

private theorem hly_dyadic_profile_sum_gap (p : ℕ) :
    p + (∑ k ∈ Finset.range p, (p-k)*(2 : ℕ)^k) + 2 = 2*2^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ]
    have hSum :
        (∑ k ∈ Finset.range p, (p+1-k)*(2 : ℕ)^k) =
        (∑ k ∈ Finset.range p, (p-k)*(2 : ℕ)^k) + ∑ k ∈ Finset.range p, (2 : ℕ)^k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk₀ := Finset.mem_range.1 hk
      rw [show p+1-k = (p-k)+1 by omega,add_mul,one_mul]
    rw [hSum, show p+1-p=1 by omega,one_mul,pow_succ]
    have hCount := hly_dyadic_profile_count p
    omega

private theorem hly_two_pow_ratio_exact {k p : ℕ} (hk : k ≤ p) :
    (2 : ℝ)^k/(2 : ℝ)^p = (1/2 : ℝ)^(p-k) := by
  have hB : (0 : ℝ) < (2 : ℝ)^p := pow_pos (by norm_num) _
  have hInv : (1/2 : ℝ)^(p-k) * (2 : ℝ)^(p-k) = 1 := by rw [← mul_pow]; norm_num
  have hProd : (2 : ℝ)^p = (2 : ℝ)^(p-k)*(2 : ℝ)^k := by rw [← pow_add,Nat.sub_add_cancel hk]
  apply (div_eq_iff hB.ne').2
  rw [hProd,← mul_assoc,hInv,one_mul]

def hlyDyadicRootWidthProfile (p : ℕ) : ℝ :=
  (1/(2 : ℝ)^p) * ∏ k ∈ Finset.range p, ((2 : ℝ)^k/(2 : ℝ)^p)^((2 : ℕ)^k)

theorem hly_dyadic_root_width_profile_exact (p : ℕ) :
    hlyDyadicRootWidthProfile p = (1/4 : ℝ)^((2 : ℕ)^p-1) := by
  have hRoot : 1/(2 : ℝ)^p = (1/2 : ℝ)^p := by
    simpa using (hly_two_pow_ratio_exact (k := 0) (p := p) (Nat.zero_le _))
  have hProd : (∏ k ∈ Finset.range p, ((2 : ℝ)^k/(2 : ℝ)^p)^((2 : ℕ)^k)) =
      (1/2 : ℝ)^(∑ k ∈ Finset.range p, (p-k)*(2 : ℕ)^k) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl (fun k hk => ?_)
    rw [hly_two_pow_ratio_exact (Finset.mem_range.1 hk).le,pow_mul]
  have hg := hly_dyadic_profile_sum_gap p
  have hExp : p + (∑ k ∈ Finset.range p, (p-k)*(2 : ℕ)^k) =
      2*((2 : ℕ)^p-1) := by omega
  rw [hlyDyadicRootWidthProfile,hRoot,hProd,← pow_add,hExp,pow_mul]
  norm_num

private theorem hly_factorial_block_lower (m k : ℕ) :
    m.factorial * m^k ≤ (m+k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (m.factorial*m^k)*m := by rw [pow_succ, mul_assoc]
      _ ≤ (m+k).factorial*m := Nat.mul_le_mul_right _ ih
      _ ≤ (m+k).factorial*(m+k+1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by
        change (m+k).factorial*(m+k+1) = ((m+k)+1).factorial
        rw [Nat.factorial_succ,mul_comm]

theorem hly_dyadic_factorial_no_stirling (p : ℕ) :
    (((2 : ℝ)^p)/4)^((2 : ℕ)^p) ≤ (((2 : ℕ)^p).factorial : ℝ) := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    let m : ℕ := 2^p
    have hM : (m : ℝ) = (2 : ℝ)^p := by simp [m]
    have hBlock : (m.factorial : ℝ)*(m : ℝ)^m ≤ ((m+m).factorial : ℝ) := by
      exact_mod_cast hly_factorial_block_lower m m
    have hh : ((m : ℝ)/4)^m ≤ (m.factorial : ℝ) := by simpa only [hM,m] using ih
    have hIDN : (2 : ℕ)^(p+1) = m+m := by rw [pow_succ]; dsimp [m]; omega
    have hID : (2 : ℝ)^(p+1) = (m : ℝ)+(m : ℝ) := by rw [pow_succ,hM]; ring
    rw [hIDN,hID]
    calc
      _ = (((m : ℝ)/4)*(m : ℝ))^m := by
        rw [pow_add,← mul_pow]
        congr 1 <;> ring
      _ = ((m : ℝ)/4)^m * (m : ℝ)^m := by rw [mul_pow]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hh (by positivity)).trans hBlock

private theorem hly_profile_prod_mono (p : ℕ) (f g : ℕ → ℝ)
    (h₀ : ∀ k, 0 ≤ f k) (h₁ : ∀ k, f k ≤ g k) :
    (∏ k ∈ Finset.range p, f k) ≤ ∏ k ∈ Finset.range p, g k := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    exact mul_le_mul ih (h₁ p) (h₀ p)
      (Finset.prod_nonneg (fun k _ => (h₀ k).trans (h₁ k)))

theorem hly_dyadic_root_factorial_profile_lower (p : ℕ) :
    (((2 : ℝ)^p)/64)^((2 : ℕ)^p) ≤
      (1/(2 : ℝ)^p) * ∏ k ∈ Finset.range p,
        (((2 : ℕ)^k).factorial : ℝ) * ((2 : ℝ)^k/(2 : ℝ)^p)^((2 : ℕ)^k) := by
  let n := (2 : ℝ)^p
  let m := (2 : ℕ)^p
  let q (k : ℕ) := (2 : ℝ)^k/n
  let F := ∏ k ∈ Finset.range p, q k ^ ((2 : ℕ)^k)
  have hn : 0 < n := by dsimp [n]; positivity
  have hN : (0 : ℕ) < m := by dsimp [m]; positivity
  have h1 : 1 ≤ m := hN
  have hW : (1/n)*F = (1/4 : ℝ)^(m-1) := hly_dyadic_root_width_profile_exact p
  have hF : F = n*(1/4 : ℝ)^(m-1) := by
    calc
      _ = n*((1/n)*F) := by field_simp [hn.ne']
      _ = _ := by rw [hW]
  have hFactor (k : ℕ) :
      ((n/4)^((2 : ℕ)^k) * (q k ^ ((2 : ℕ)^k))^2) ≤
        (((2 : ℕ)^k).factorial : ℝ) * q k ^ ((2 : ℕ)^k) := by
    have hq0 : 0 ≤ q k := by unfold q; positivity
    have h := mul_le_mul_of_nonneg_right (hly_dyadic_factorial_no_stirling k)
      (pow_nonneg hq0 ((2 : ℕ)^k))
    have hEq : (n/4)^((2 : ℕ)^k) * (q k ^ ((2 : ℕ)^k))^2 =
        (((2 : ℝ)^k)/4)^((2 : ℕ)^k) * q k ^ ((2 : ℕ)^k) := by
      rw [pow_two]
      calc
        _ = (((n/4)*q k)^((2 : ℕ)^k)) * q k ^ ((2 : ℕ)^k) := by rw [mul_pow]; ring
        _ = _ := by
          have he : (n/4)*q k = (2 : ℝ)^k/4 := by dsimp [q]; field_simp [hn.ne'] <;> ring
          rw [he]
    rw [hEq]
    exact h
  have hProd : (∏ k ∈ Finset.range p,
      ((n/4)^((2 : ℕ)^k) * (q k ^ ((2 : ℕ)^k))^2)) ≤
      ∏ k ∈ Finset.range p, (((2 : ℕ)^k).factorial : ℝ) * q k ^ ((2 : ℕ)^k) :=
    hly_profile_prod_mono p _ _ (fun k => by positivity) hFactor
  have hSum : ∑ k ∈ Finset.range p, (2 : ℕ)^k = m-1 := by
    have h := hly_dyadic_profile_count p
    dsimp [m]
    omega
  have hFactored :
      (∏ k ∈ Finset.range p, ((n/4)^((2 : ℕ)^k) * (q k ^ ((2 : ℕ)^k))^2)) =
        (n/4)^(m-1)*F^2 := by
    rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,hSum]
    congr 1
    rw [pow_two]
    simp only [pow_two, ← Finset.prod_mul_distrib, F]
  have hG : (1/n)*((n/4)^(m-1)*F^2) = n^m*(1/64 : ℝ)^(m-1) := by
    let j := m-1
    have hm : j+1 = m := by dsimp [j]; omega
    have h4 : (n/4)^j = n^j*(1/4 : ℝ)^j := by
      rw [show n/4=n*(1/4 : ℝ) by ring,mul_pow]
    have h64 : (1/4 : ℝ)^j * (1/4 : ℝ)^j * (1/4 : ℝ)^j = (1/64 : ℝ)^j := by
      rw [← mul_pow,← mul_pow]
      congr 1 <;> norm_num
    rw [hF]
    change (1/n)*((n/4)^j*(n*(1/4 : ℝ)^j)^2) = n^m*(1/64 : ℝ)^j
    calc
      _ = (n^j*n) * ((1/4 : ℝ)^j * (1/4 : ℝ)^j * (1/4 : ℝ)^j) := by
        rw [h4]
        field_simp [hn.ne'] <;> ring
      _ = _ := by rw [h64,← pow_succ,hm]
  have h64 : (1/64 : ℝ)^m ≤ (1/64 : ℝ)^(m-1) := by
    calc
      _ = (1/64 : ℝ)^(m-1)*(1/64 : ℝ) := by nth_rw 1 [← Nat.sub_add_cancel h1]; rw [pow_succ]
      _ ≤ (1/64 : ℝ)^(m-1)*1 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := mul_one _
  rw [hFactored] at hProd
  change (n/64)^m ≤ (1/n)*_
  calc
    _ = n^m*(1/64 : ℝ)^m := by rw [← mul_pow]; congr 1 <;> ring
    _ ≤ n^m*(1/64 : ℝ)^(m-1) := mul_le_mul_of_nonneg_left h64 (by positivity)
    _ = (1/n)*((n/4)^(m-1)*F^2) := hG.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hProd (by positivity)

end
end CriticalRange
