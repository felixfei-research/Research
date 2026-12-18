import GWEntropyAnnealed
import FringeAggregate

open scoped BigOperators ENNReal
open Finset
noncomputable section
namespace GWCover

theorem reciprocal_sqrt_sum (n : ℕ) :
    (∑ k∈Finset.range n, (Real.sqrt ((k:ℝ)+1))⁻¹)≤2*Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast
    have hS := Real.sq_sqrt (show 0≤(n:ℝ) by positivity)
    have hT := Real.sq_sqrt (show 0≤(n:ℝ)+1 by positivity)
    have hmono := Real.sqrt_le_sqrt (show (n:ℝ)≤n+1 by linarith)
    have hpos : 0<Real.sqrt ((n:ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
    have hw : 0≤(Real.sqrt ((n:ℝ)+1)-Real.sqrt n)*Real.sqrt ((n:ℝ)+1) -
        (Real.sqrt ((n:ℝ)+1)-Real.sqrt n)*Real.sqrt n := by
      nlinarith [sq_nonneg (Real.sqrt ((n:ℝ)+1)-Real.sqrt n)]
    have hR : (Real.sqrt ((n:ℝ)+1))⁻¹ ≤ 2*(Real.sqrt ((n:ℝ)+1)-Real.sqrt n) := by
      apply (inv_le_iff_one_le_mul₀ hpos).mpr
      nlinarith
    linarith

/-- Split the conditioned fringe identity into the small-size and large-size terms
under the local-CLT ratio, total-size and survival bounds used in the manuscript. -/
theorem conditioned_fringe_growth (n r : ℕ) (hn : 1≤n) (hr : 1≤r) (hrn : r*r≤n)
    (a R : ℕ→ℝ) (ha : ∀ m,0≤a m) (hR : ∀ m,0≤R m)
    {A B C : ℝ} (hA : 0≤A) (hB : 0≤B) (hC : 0≤C)
    (hRatio : ∀ m≤n,R m ≤ A*Real.sqrt n / Real.sqrt ((n-m:ℕ)+1:ℝ))
    (hSize : ∀ m,0<m → a m≤B/((m:ℝ)*Real.sqrt m))
    (hSurv : ∑ m∈Finset.range (n+1),a m≤ C/r) :
    (n:ℝ)*(∑ m∈Finset.range (n+1), a m*R m) ≤
      (2*A*C+16*A*B)*(n:ℝ)/r := by
  have hnp : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hsp : 0<Real.sqrt n := Real.sqrt_pos.mpr hnp
  have hrc : 0<(r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hrs : (r:ℝ)≤Real.sqrt n := by
    nlinarith [Real.sq_sqrt hnp.le, Real.sqrt_nonneg (n:ℝ), (show (r:ℝ)*(r:ℝ)≤n by exact_mod_cast hrn)]
  have hshort (m : ℕ) (hm : 2*m≤n) : R m≤2*A := by
    have hmn : m≤n := by omega
    have hs : Real.sqrt n ≤ 2*Real.sqrt ((n-m:ℕ)+1:ℝ) := by
      have hp : (n:ℝ)≤4*((n-m:ℕ)+1:ℝ) := by
        rw [Nat.cast_sub hmn]
        exact_mod_cast (show n ≤ 4*(n-m+1) by omega)
      have h1 := Real.sqrt_le_sqrt hp
      rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),show Real.sqrt 4=2 by norm_num] at h1
      exact h1
    apply (hRatio m hmn).trans
    apply (div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mpr
    nlinarith [mul_le_mul_of_nonneg_left hs hA]
  have hlong (m : ℕ) (hmn : m≤n) (hm : ¬2*m≤n) :
      (n:ℝ)*(a m*R m)≤4*A*B*(Real.sqrt ((n-m:ℕ)+1:ℝ))⁻¹ := by
    let d := Real.sqrt ((n-m:ℕ)+1:ℝ)
    have hd : 0<d := Real.sqrt_pos.mpr (by positivity)
    have hmp : 0<(m:ℝ) := by exact_mod_cast (show 0<m by omega)
    have hms : 0<Real.sqrt m := Real.sqrt_pos.mpr hmp
    have hmR : (n:ℝ)≤2*(m:ℝ) := by exact_mod_cast (show n≤2*m by omega)
    have hs : Real.sqrt n≤2*Real.sqrt m := by
      have he := Real.sqrt_le_sqrt (show (n:ℝ)≤4*(m:ℝ) by linarith)
      rwa [Real.sqrt_mul (by norm_num : 0≤(4:ℝ)),show Real.sqrt 4=2 by norm_num] at he
    have hQ : (n:ℝ)*a m≤2*B/(Real.sqrt m) := by
      apply (le_div_iff₀ hms).mpr
      have he := (le_div_iff₀ (mul_pos hmp hms)).mp (hSize m (by exact_mod_cast hmp))
      nlinarith [mul_le_mul_of_nonneg_right hmR (mul_nonneg (ha m) hms.le)]
    have hL : R m≤ 2*A*Real.sqrt m/d := by
      refine (hRatio m hmn).trans ?_
      exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hs hA]) hd.le
    calc
      _ = ((n:ℝ)*a m)*R m := by ring
      _ ≤ (2*B/Real.sqrt m)*(2*A*Real.sqrt m/d) :=
        mul_le_mul hQ hL (hR m) (by positivity)
      _ = _ := by change _ = 4*A*B*d⁻¹; field_simp [hms.ne',hd.ne'] <;> ring
  have ht (m) (hmn : m∈Finset.range (n+1)) :
      (n:ℝ)*(a m*R m)≤2*A*n*a m + 4*A*B*(Real.sqrt ((n-m:ℕ)+1:ℝ))⁻¹ := by
    by_cases hm : 2*m≤n
    · have hh := mul_le_mul_of_nonneg_left (hshort m hm) (mul_nonneg hnp.le (ha m))
      have hz : 0 ≤ 4*A*B*(Real.sqrt ((n-m:ℕ)+1:ℝ))⁻¹ := by positivity
      nlinarith
    · have hh := hlong m (by have := Finset.mem_range.mp hmn; omega) hm
      have hz : 0≤2*A*n*a m := mul_nonneg (by positivity) (ha m)
      linarith
  have hsum : (∑ m∈Finset.range (n+1), (Real.sqrt ((n-m:ℕ)+1:ℝ))⁻¹) ≤ 4*Real.sqrt n := by
    have hE := reciprocal_sqrt_sum (n+1)
    rw [←Finset.sum_range_reflect (fun m=>(Real.sqrt ((m:ℝ)+1))⁻¹) (n+1)] at hE
    have H : Real.sqrt (n+1:ℕ) ≤ 2*Real.sqrt n := by
      have hh : ((n+1:ℕ):ℝ)≤4*(n:ℝ) := by exact_mod_cast (show n+1≤4*n by omega)
      have hh' := Real.sqrt_le_sqrt hh
      rw [Real.sqrt_mul (by norm_num : 0≤(4:ℝ))] at hh'
      simpa only [show Real.sqrt 4=2 by norm_num] using hh'
    have hE' : (∑ m∈Finset.range (n+1), (Real.sqrt ((n-m:ℕ)+1:ℝ))⁻¹) ≤
        2*Real.sqrt (n+1:ℕ) := by
      simpa only [Nat.add_sub_cancel] using hE
    linarith
  have hlast : Real.sqrt n≤(n:ℝ)/r := by
    apply (le_div_iff₀ hrc).mpr
    nlinarith [Real.sq_sqrt hnp.le, mul_le_mul_of_nonneg_left hrs hsp.le]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ m∈Finset.range (n+1), (2*A*n*a m + 4*A*B*(Real.sqrt ((n-m:ℕ)+1:ℝ))⁻¹) :=
      Finset.sum_le_sum ht
    _ ≤ (2*A*C+16*A*B)*(n:ℝ)/r := by
      rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
      have he := mul_le_mul_of_nonneg_left hSurv (show 0≤2*A*(n:ℝ) by positivity)
      have hL : (∑ m∈Finset.range (n+1), (Real.sqrt ((n-m:ℕ)+1:ℝ))⁻¹) ≤ 4*((n:ℝ)/r) :=
        hsum.trans (mul_le_mul_of_nonneg_left hlast (by norm_num))
      have hf := mul_le_mul_of_nonneg_left hL (show 0≤4*A*B by positivity)
      calc
        _ ≤ _ := add_le_add he hf
        _ = _ := by ring

#print axioms conditioned_fringe_growth
end GWCover
