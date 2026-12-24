import CriticalRange.HLYRootedDoublingRecurrence
import CriticalRange.HLYDyadicRootWidthFactorialNumeric
import CriticalRange.HLYGammaZeroNumericLadder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matched coefficient from exact generation products

The root gives one factor at k=0 before the following levels.
The grouped lower estimate has a fixed coefficient independent of
the chosen beta gap, and uses no stochastic lower moment premise.
-/

open scoped BigOperators

namespace CriticalRange
namespace HLYGammaZeroNumeric
noncomputable section

private theorem hly_pull_rooted_common_factor
    (p : ℕ) (A : ℝ) (z : ℕ → ℝ) (w : ℕ → ℝ) :
    (A*z 0) * (∏ k ∈ Finset.range p, w k*(A*z (k+1))^((2 : ℕ)^k)) =
      A^((2 : ℕ)^p) * (z 0 * ∏ k ∈ Finset.range p, w k*z (k+1)^((2 : ℕ)^k)) := by
  have hProd :
      (∏ k ∈ Finset.range p, w k*(A*z (k+1))^((2 : ℕ)^k)) =
        (∏ k ∈ Finset.range p, A^((2 : ℕ)^k)) *
          ∏ k ∈ Finset.range p, w k*z (k+1)^((2 : ℕ)^k) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun k _ => ?_)
    rw [mul_pow]
    ring
  rw [hProd,Finset.prod_pow_eq_pow_sum]
  have hCount : (∑ k ∈ Finset.range p, (2 : ℕ)^k)+1 = 2^p := by
    simpa only [Nat.add_comm] using hly_rooted_doubling_tail_count p
  rw [← hCount,pow_succ]
  ring

private theorem hly_range_product_pow_real (f : ℕ → ℝ) (p d : ℕ) :
    (∏ k ∈ Finset.range p, f k)^d = ∏ k ∈ Finset.range p, (f k)^d := by
  induction p with
  | zero => simp
  | succ p ih => rw [Finset.prod_range_succ,Finset.prod_range_succ,mul_pow,ih]

private theorem hly_range_product_mono_real {f g : ℕ → ℝ} (p : ℕ)
    (hn : ∀ k, 0 ≤ f k) (hle : ∀ k, f k ≤ g k) :
    (∏ k ∈ Finset.range p, f k) ≤ ∏ k ∈ Finset.range p, g k := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    exact mul_le_mul ih (hle p) (hn p) (Finset.prod_nonneg (fun k _ => (hn k).trans (hle k)))

private theorem hly_const_quarter_pow_tail (p : ℕ) :
    (1/4 : ℝ)^((2 : ℕ)^p) ≤ (1/4 : ℝ)^((2 : ℕ)^p-1) := by
  have hpos : 1 ≤ (2 : ℕ)^p := Nat.pow_pos (by decide : 0 < (2 : ℕ))
  have he : (2 : ℕ)^p-1+1 = 2^p := by omega
  calc
    _ = (1/4 : ℝ)^((2 : ℕ)^p-1)*(1/4 : ℝ) := by rw [← pow_succ,he]
    _ ≤ (1/4 : ℝ)^((2 : ℕ)^p-1)*1 := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    _ = _ := mul_one _

def hlyGroupedRootWidth (d p : ℕ) (A : ℝ) : ℝ :=
  (A/(2 : ℝ)^p)^d *
    ∏ k ∈ Finset.range p, ((A*hlyGammaZeroRelative p k)^d)^((2 : ℕ)^k)

def hlyGroupedRootRadial (p : ℕ) (C : ℕ → ℝ) : ℝ :=
  C 0 * ∏ k ∈ Finset.range p, (((2 : ℕ)^k).factorial : ℝ)*C k^((2 : ℕ)^k)

theorem hly_grouped_root_width_lower (d p : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    (A/4)^(d*((2 : ℕ)^p)) ≤ hlyGroupedRootWidth d p A := by
  let n := (2 : ℕ)^p
  let z : ℕ → ℝ := fun i => match i with
    | 0 => 1/(2 : ℝ)^p
    | k+1 => hlyGammaZeroRelative p k
  let U := (A/(2 : ℝ)^p) * ∏ k ∈ Finset.range p, (A*hlyGammaZeroRelative p k)^((2 : ℕ)^k)
  have hU : U = A^n*hlyDyadicRootWidthProfile p := by
    have h := hly_pull_rooted_common_factor p A z (fun _ => 1)
    simpa only [U,z,n,hlyDyadicRootWidthProfile,hlyGammaZeroRelative,one_mul,div_eq_mul_inv,
      mul_one] using h
  have hu : (A/4)^n ≤ U := by
    rw [hU,hly_dyadic_root_width_profile_exact]
    calc
      _ = A^n*(1/4 : ℝ)^n := by rw [← mul_pow]; congr 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hly_const_quarter_pow_tail p) (pow_nonneg hA _)
  have hUpow : U^d = hlyGroupedRootWidth d p A := by
    unfold U hlyGroupedRootWidth
    rw [mul_pow,hly_range_product_pow_real]
    congr 1
    exact Finset.prod_congr rfl (fun k _ => by simp only [← pow_mul,Nat.mul_comm])
  calc
    _ = ((A/4)^n)^d := by rw [← pow_mul,Nat.mul_comm]
    _ ≤ U^d := pow_le_pow_left₀ (by positivity) hu _
    _ = _ := hUpow

theorem hly_grouped_root_radial_lower (p : ℕ) {D : ℝ} (hD : 0 ≤ D) (C : ℕ → ℝ)
    (hC : ∀ k, D*hlyGammaZeroRelative p k ≤ C k) :
    (D*(2 : ℝ)^p/64)^((2 : ℕ)^p) ≤ hlyGroupedRootRadial p C := by
  let n := (2 : ℕ)^p
  let z : ℕ → ℝ := fun i => match i with
    | 0 => 1/(2 : ℝ)^p
    | k+1 => hlyGammaZeroRelative p k
  let w (k : ℕ) := (((2 : ℕ)^k).factorial : ℝ)
  let F := (1/(2 : ℝ)^p) * ∏ k ∈ Finset.range p, w k*(hlyGammaZeroRelative p k)^((2 : ℕ)^k)
  have hF : ((2 : ℝ)^p/64)^n ≤ F := hly_dyadic_root_factorial_profile_lower p
  have hC0 : D*z 0 ≤ C 0 := by simpa only [z,hlyGammaZeroRelative,pow_zero] using hC 0
  have hNon (k : ℕ) : 0 ≤ D*hlyGammaZeroRelative p k := by unfold hlyGammaZeroRelative; positivity
  have hProd :
      (∏ k ∈ Finset.range p, w k*(D*z (k+1))^((2 : ℕ)^k)) ≤
        ∏ k ∈ Finset.range p, w k*C k^((2 : ℕ)^k) :=
    hly_range_product_mono_real p
      (fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hNon k) _))
      (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hNon k) (hC k) _) (Nat.cast_nonneg _))
  have hNonProd : 0 ≤ ∏ k ∈ Finset.range p, w k*(D*z (k+1))^((2 : ℕ)^k) :=
    Finset.prod_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hNon k) _))
  have hC0non : 0 ≤ C 0 := (hNon 0).trans (hC 0)
  calc
    _ = D^n*((2 : ℝ)^p/64)^n := by rw [← mul_pow]; congr 1 <;> ring
    _ ≤ D^n*F := mul_le_mul_of_nonneg_left hF (pow_nonneg hD _)
    _ = (D*z 0)*(∏ k ∈ Finset.range p, w k*(D*z (k+1))^((2 : ℕ)^k)) :=
      (hly_pull_rooted_common_factor p D z w).symm
    _ ≤ _ := mul_le_mul hC0 hProd hNonProd hC0non

theorem hly_matched_grouped_lower_coefficient (d p : ℕ) {A D : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (C : ℕ → ℝ)
    (hC : ∀ k, D*hlyGammaZeroRelative p k ≤ C k) :
    ((A/4)^d * (D*(2 : ℝ)^p/64))^((2 : ℕ)^p) ≤
      hlyGroupedRootWidth d p A * hlyGroupedRootRadial p C := by
  have hW := hly_grouped_root_width_lower d p hA
  have hR := hly_grouped_root_radial_lower p hD C hC
  rw [mul_pow,← pow_mul]
  exact mul_le_mul hW hR (by positivity) ((by positivity : 0 ≤ (A/4)^(d*((2 : ℕ)^p))).trans hW)

end
end HLYGammaZeroNumeric
end CriticalRange
