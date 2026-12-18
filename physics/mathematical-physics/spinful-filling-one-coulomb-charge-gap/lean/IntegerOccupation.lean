import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Fin
open scoped BigOperators
namespace IntegerOccupation
def value (r : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n+1, d => d 0 + r*value r n (fun j => d (j+1))
theorem value_eq_sum (r : ℝ) (n : ℕ) (d : ℕ → ℝ) :
    value r n d = ∑ j ∈ Finset.range n, r^j*d j := by
  induction n generalizing d with
  | zero => simp [value]
  | succ n ih =>
    rw [value, ih, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Finset.mul_sum, pow_succ]
    rw [add_comm (d 0)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
theorem geometric (r : ℝ) (hr : 0 ≤ r) (h1 : r < 1) (n : ℕ) (d : ℕ → ℝ)
    (hd : ∀ j < n, |d j| ≤ 1) : |value r n d| ≤ 1/(1-r) := by
  induction n generalizing d with
  | zero => simp [value, show 0 ≤ 1-r by linarith]
  | succ n ih =>
    rw [value]
    have hi := ih (fun j => d (j+1)) (fun j hj => hd _ (by omega))
    calc
      _ ≤ |d 0| + |r*value r n (fun j => d (j+1))| := abs_add_le .. 
      _ ≤ 1+r*(1/(1-r)) := by
        rw [abs_mul,abs_of_nonneg hr]
        exact add_le_add (hd 0 (by omega)) (mul_le_mul_of_nonneg_left hi hr)
      _ = _ := by field_simp [show 1-r ≠ 0 by linarith]; ring
theorem first_bounds (r : ℝ) (hr : 0 < r) (h1 : r < 1/2) (n : ℕ) (d : ℕ → ℝ)
    (hd : ∀ j < n, d j = -1 ∨ d j = 0 ∨ d j = 1) :
    (value r n d = 0 ∧ value (r^2) n d = 0) ∨
    ∃ j < n, d j ≠ 0 ∧ (∀ l < j, d l=0) ∧
      r^j*((1-2*r)/(1-r)) ≤ |value r n d| ∧
      |value (r^2) n d| ≤ (r^2)^j/(1-r^2) := by
  have h2 : r^2 < 1 := by nlinarith
  induction n generalizing d with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ n ih =>
    by_cases h : d 0 = 0
    · rcases ih (fun j => d (j+1)) (fun j hj => hd _ (by omega)) with ⟨hX,hY⟩ | ⟨j,hj,hne,hz,hX,hY⟩
      · left
        simp [value,h,hX,hY]
      · right
        refine ⟨j+1,by omega,hne,?_,?_,?_⟩
        · intro l hl
          cases l with
          | zero => exact h
          | succ l => exact hz l (by omega)
        · simp only [value,h,zero_add,abs_mul,abs_of_nonneg hr.le,pow_succ]
          convert mul_le_mul_of_nonneg_left hX hr.le using 1
          ring
        · simp only [value,h,zero_add,abs_mul,abs_of_nonneg (sq_nonneg r),show (r^2)^(j+1) = (r^2)^j*(r^2) from pow_succ _ _]
          convert mul_le_mul_of_nonneg_left hY (sq_nonneg r) using 1
          ring
    · right
      have hD i (hi : i < n+1) : |d i| ≤ 1 := by rcases hd i hi with h|h|h <;> rw [h] <;> norm_num
      have h0 : |d 0|=1 := by
        rcases hd 0 (by omega) with hh|hh|hh
        · norm_num [hh]
        · contradiction
        · norm_num [hh]
      refine ⟨0,by omega,h,by omega,?_,?_⟩
      · have hb := geometric r hr.le (by linarith) n (fun j => d (j+1)) (fun j hj => hD _ (by omega))
        have hx := abs_add_le (value r (n+1) d) (-(r*value r n (fun j => d (j+1))))
        rw [show value r (n+1) d + -(r*value r n (fun j => d (j+1))) = d 0 by simp only [value]; ring,
          h0,abs_neg,abs_mul,abs_of_nonneg hr.le] at hx
        rw [pow_zero,one_mul]
        have he : (1-2*r)/(1-r)=1-r*(1/(1-r)) := by
          field_simp [show 1-r ≠ 0 by linarith]
          <;> ring
        rw [he]
        linarith [mul_le_mul_of_nonneg_left hb hr.le]
      · simpa using geometric (r^2) (sq_nonneg _) h2 (n+1) d hD
theorem detector (r : ℝ) (hr : 0 < r) (h1 : r < 1/2) (n : ℕ) (d : ℕ → ℝ)
    (hd : ∀ j < n, d j = -1 ∨ d j = 0 ∨ d j = 1) :
    |∑ j ∈ Finset.range n, r^(2*j)*d j| ≤
      ((1-r)^2/((1-r^2)*(1-2*r)^2))*(∑ j ∈ Finset.range n, r^j*d j)^2 := by
  simp_rw [pow_mul]
  rw [← value_eq_sum, ← value_eq_sum]
  rcases first_bounds r hr h1 n d hd with ⟨hx,hy⟩ | ⟨j,_,_,_,hx,hy⟩
  · simp [hx,hy]
  · have h2 : 0 < 1-r^2 := by nlinarith
    have hm : 0 < 1-2*r := by linarith
    have hp : 0 < 1-r := by linarith
    have hc : 0 ≤ (1-r)^2/((1-r^2)*(1-2*r)^2) := by positivity
    have hs := pow_le_pow_left₀ (show 0 ≤ r^j*((1-2*r)/(1-r)) by positivity) hx 2
    rw [sq_abs] at hs
    apply hy.trans
    calc
      _ = ((1-r)^2/((1-r^2)*(1-2*r)^2))*(r^j*((1-2*r)/(1-r)))^2 := by
        rw [← pow_mul, mul_comm 2 j, pow_mul]
        field_simp [h2.ne',hm.ne',hp.ne', show 1-r*2 ≠ 0 by linarith]
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hc
end IntegerOccupation
#print axioms IntegerOccupation.first_bounds
#print axioms IntegerOccupation.detector
