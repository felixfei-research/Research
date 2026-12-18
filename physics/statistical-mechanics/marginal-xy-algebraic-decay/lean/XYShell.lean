import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
open scoped BigOperators
namespace XYShell
noncomputable section
def profile (m : ℕ) (g : ℕ → ℝ) (i : ℕ) : ℝ := if i<m then (g i)^2 else 0
def band (N d : ℕ) (w : ℕ → ℝ) := ∑ j ∈ Finset.range N, ∑ r ∈ Finset.range (d+1), w (j+r)

theorem shift_bound (N m r : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ Finset.range N, profile m g (j+r)) ≤ ∑ i ∈ Finset.range m, (g i)^2 := by
  have hsplit : ∀ n, (∑ i ∈ Finset.range (r+n), profile m g i) =
      (∑ i ∈ Finset.range r, profile m g i) +
      ∑ j ∈ Finset.range n, profile m g (j+r) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show r+(n+1)=r+n+1 by omega, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      rw [Nat.add_comm r n]
      ring
  have hnon : 0 ≤ ∑ i ∈ Finset.range r, profile m g i :=
    Finset.sum_nonneg (fun i _ => by unfold profile; split <;> positivity)
  have hmono : (∑ i ∈ Finset.range (r+N), profile m g i) ≤
      ∑ i ∈ Finset.range m, (g i)^2 := by
    by_cases h : r+N ≤ m
    · calc
        _ ≤ ∑ i ∈ Finset.range m, profile m g i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
            (fun i _ _ => by unfold profile; split <;> positivity)
        _ = _ := Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi))
    · have hm : m ≤ r+N := by omega
      suffices (∑ i ∈ Finset.range (r+N), profile m g i) =
          ∑ i ∈ Finset.range m, (g i)^2 by exact le_of_eq this
      rw [← Finset.sum_subset (Finset.range_mono hm) (fun i _ hi => by
        unfold profile
        rw [if_neg (fun ht => hi (Finset.mem_range.mpr ht))])]
      exact Finset.sum_congr rfl (fun i hi => if_pos (Finset.mem_range.mp hi))
  rw [hsplit] at hmono
  linarith

theorem band_bound (N m d : ℕ) (g : ℕ → ℝ) :
    band N d (profile m g) ≤ ((d:ℝ)+1) * ∑ i ∈ Finset.range m, (g i)^2 := by
  unfold band
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _r ∈ Finset.range (d+1), ∑ i ∈ Finset.range m, (g i)^2 :=
      Finset.sum_le_sum (fun r _ => shift_bound N m r g)
    _ = _ := by simp

theorem poly_geom (d : ℕ) : ((d:ℝ)+1)^2 ≤ 16*(3/2:ℝ)^d := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    by_cases h : d < 4
    · interval_cases d <;> norm_num
    · have hd : (4:ℝ) ≤ d := by exact_mod_cast (show 4 ≤ d by omega)
      have hh : ((d:ℝ)+2)^2 ≤ (3/2)*((d:ℝ)+1)^2 := by
        nlinarith [sq_nonneg ((d:ℝ)-4)]
      push_cast
      rw [pow_succ]
      calc
        ((d:ℝ)+1+1)^2 = ((d:ℝ)+2)^2 := by ring
        _ ≤ (3/2)*((d:ℝ)+1)^2 := hh
        _ ≤ (3/2)*(16*(3/2:ℝ)^d) := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = _ := by ring

theorem exp_bound (ε : ℝ) (hε : ε ≤ Real.log (3/2)) (d : ℕ) :
    Real.exp (ε * ((d:ℝ)+1)) ≤ (3/2:ℝ)^(d+1) := by
  have h := Real.exp_le_exp.mpr hε
  rw [Real.exp_log (by norm_num : 0 < (3/2:ℝ))] at h
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_add, mul_comm ε, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos ε).le h _

def weighted (ε : ℝ) (N m d : ℕ) (g : ℕ → ℝ) : ℝ :=
  (1/4:ℝ)^d * Real.exp (ε*((d:ℝ)+1)) * ((d:ℝ)+1) * band N d (profile m g)

theorem weight_bound (ε : ℝ) (hε : ε ≤ Real.log (3/2)) (N m d : ℕ) (g : ℕ → ℝ) :
    weighted ε N m d g ≤ 24*(9/16:ℝ)^d*(∑ i ∈ Finset.range m, (g i)^2) := by
  have H : 0 ≤ ∑ i ∈ Finset.range m, (g i)^2 := Finset.sum_nonneg (by intro i _; positivity)
  unfold weighted
  calc
    _ ≤ (1/4:ℝ)^d * Real.exp (ε*((d:ℝ)+1)) * ((d:ℝ)+1) *
          (((d:ℝ)+1)*(∑ i ∈ Finset.range m, (g i)^2)) :=
          mul_le_mul_of_nonneg_left (band_bound N m d g) (by positivity)
    _ = (1/4:ℝ)^d * Real.exp (ε*((d:ℝ)+1)) * (((d:ℝ)+1)^2) *
          (∑ i ∈ Finset.range m, (g i)^2) := by ring
    _ ≤ (1/4:ℝ)^d * (3/2:ℝ)^(d+1) * (16*(3/2:ℝ)^d) *
          (∑ i ∈ Finset.range m, (g i)^2) := by
      gcongr
      · exact exp_bound ε hε d
      · exact poly_geom d
    _ = _ := by
      rw [pow_succ, show (9/16:ℝ)=(1/4)*(3/2)*(3/2) by norm_num,
        mul_pow, mul_pow]
      ring

theorem geom_finite (n : ℕ) :
    (1-9/16:ℝ)*(∑ d ∈ Finset.range n, (9/16:ℝ)^d) = 1-(9/16:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem separated_bound (ε : ℝ) (hε : ε ≤ Real.log (3/2)) (N m D : ℕ) (g : ℕ → ℝ) :
    (∑ d ∈ (Finset.range D).filter (fun d => 2≤d), weighted ε N m d g) ≤
      (384/7:ℝ) * ∑ i ∈ Finset.range m, (g i)^2 := by
  have H : 0 ≤ ∑ i ∈ Finset.range m, (g i)^2 := Finset.sum_nonneg (by intro i _; positivity)
  have hg : (∑ d ∈ Finset.range D, (9/16:ℝ)^d) ≤ 16/7 := by
    linarith [geom_finite D, show 0 ≤ (9/16:ℝ)^D by positivity]
  calc
    _ ≤ ∑ d ∈ (Finset.range D).filter (fun d => 2≤d),
        24*(9/16:ℝ)^d*(∑ i ∈ Finset.range m, (g i)^2) :=
      Finset.sum_le_sum (fun d _ => weight_bound ε hε N m d g)
    _ ≤ ∑ d ∈ Finset.range D, 24*(9/16:ℝ)^d*(∑ i ∈ Finset.range m, (g i)^2) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun d _ _ => by positivity)
    _ = 24*(∑ d ∈ Finset.range D, (9/16:ℝ)^d)*(∑ i ∈ Finset.range m, (g i)^2) := by
      rw [Finset.mul_sum (s := Finset.range D) (f := fun d => (9/16:ℝ)^d), Finset.sum_mul]
    _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hg) H]
#print axioms separated_bound
end
end XYShell
