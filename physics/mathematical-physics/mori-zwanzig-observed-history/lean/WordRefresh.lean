import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open scoped BigOperators
namespace MZ
variable {W : Type*} [Fintype W]
def mean (p : W → ℝ) (f : W → ℕ → ℝ) (i : ℕ) := ∑ w, p w * f w i

/-- Markov operator: deterministic phase advance, and an independent refresh
at the final phase. Only its restriction to phases i < N is used. -/
noncomputable def step (N : ℕ) (p : W → ℝ) (f : W → ℕ → ℝ) (w : W) (i : ℕ) :=
  if i+1 < N then f w (i+1) else mean p f 0

noncomputable def advance (N : ℕ) (p : W → ℝ) : ℕ → (W → ℕ → ℝ) → W → ℕ → ℝ
  | 0, f => f
  | k+1, f => step N p (advance N p k f)

theorem advance_centered (N : ℕ) (p : W → ℝ) (f : W → ℕ → ℝ)
    (h : ∀ i < N, mean p f i = 0) (k i : ℕ) (hi : i < N) (w : W) :
    advance N p k f w i = if i+k < N then f w (i+k) else 0 := by
  induction k generalizing i w with
  | zero => simp [advance, hi]
  | succ k ih =>
    rw [advance, step]
    split
    · rename_i hi'
      rw [ih (i+1) hi' w]
      simp only [Nat.add_assoc, Nat.add_comm (1 : ℕ) k]
    · rename_i hi'
      rw [if_neg (by omega)]
      unfold mean
      have hN : 0 < N := by omega
      simp_rw [ih 0 hN, Nat.zero_add]
      by_cases hk : k < N
      · simpa [hk, mean] using h k hk
      · simp [hk]

noncomputable def stationaryMean (N : ℕ) (p : W → ℝ) (f : W → ℕ → ℝ) :=
  (∑ i ∈ Finset.range N, mean p f i) / N

theorem stationary_invariant (N : ℕ) (p : W → ℝ)
    (hp : ∑ w, p w = 1) (f : W → ℕ → ℝ) :
    stationaryMean N p (step N p f) = stationaryMean N p f := by
  cases N with
  | zero => simp [stationaryMean]
  | succ N =>
    unfold stationaryMean
    congr 1
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hs (i : ℕ) (hi : i ∈ Finset.range N) :
        mean p (step (N+1) p f) i = mean p f (i+1) := by
      unfold mean step
      simp only [if_pos (show i+1 < N+1 by have := Finset.mem_range.mp hi; omega)]
    rw [Finset.sum_congr rfl hs]
    congr 1
    unfold mean step
    simp only [lt_irrefl, if_false, ← Finset.sum_mul, hp, one_mul]
    rfl

noncomputable def lag (N : ℕ) (p : W → ℝ) (f g : W → ℕ → ℝ) (k : ℕ) :=
  stationaryMean N p (fun w i => f w i * advance N p k g w i)

theorem lag_exact (N : ℕ) (p : W → ℝ) (f g : W → ℕ → ℝ)
    (hg : ∀ i < N, mean p g i = 0) (k : ℕ) :
    lag N p f g k = (∑ i ∈ Finset.range (N-k), mean p (fun w i => f w i * g w (i+k)) i) / N := by
  unfold lag stationaryMean
  congr 1
  have hmain : ∀ i ∈ Finset.range N,
      mean p (fun w i => f w i * advance N p k g w i) i =
      if i < N-k then mean p (fun w i => f w i * g w (i+k)) i else 0 := by
    intro i hi
    have hh := Finset.mem_range.mp hi
    unfold mean
    simp_rw [advance_centered N p g hg k i hh]
    by_cases h : i < N-k
    · simp [h, show i+k < N by omega]
    · simp [h, show ¬ i+k < N by omega]
  rw [Finset.sum_congr rfl hmain, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem lag_zero_after (N : ℕ) (p : W → ℝ) (f g : W → ℕ → ℝ)
    (hg : ∀ i < N, mean p g i = 0) (k : ℕ) (hk : N ≤ k) :
    lag N p f g k = 0 := by
  rw [lag_exact N p f g hg k, Nat.sub_eq_zero_of_le hk]
  simp

theorem lag_taper (N : ℕ) (p : W → ℝ) (f g : W → ℕ → ℝ)
    (hg : ∀ i < N, mean p g i = 0) (k : ℕ) (hk : k < N)
    (U : ℝ)
    (hU : (∑ i ∈ Finset.range (N-k), mean p (fun w i => f w i * g w (i+k)) i) = (↑(N-k) : ℝ) * U) :
    lag N p f g k = (1-(k:ℝ)/N)*U := by
  rw [lag_exact N p f g hg k, hU, Nat.cast_sub (Nat.le_of_lt hk)]
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp
end MZ
#print axioms MZ.stationary_invariant
#print axioms MZ.lag_taper
#print axioms MZ.lag_zero_after

namespace MZ
variable {W : Type*} [Fintype W] [DecidableEq W]

noncomputable def kernel (N : ℕ) (p : W → ℝ)
    (s t : W × Fin N) : ℝ :=
  if s.2.val+1 < N then
    if t.1 = s.1 ∧ t.2.val = s.2.val+1 then 1 else 0
  else if t.2.val = 0 then p t.1 else 0

theorem kernel_action (N : ℕ) (p : W → ℝ) (f : W → ℕ → ℝ) (s : W × Fin N) :
    (∑ t : W × Fin N, kernel N p s t * f t.1 t.2.val) = step N p f s.1 s.2.val := by
  rw [Fintype.sum_prod_type]
  by_cases h : s.2.val+1 < N
  · let j : Fin N := ⟨s.2.val+1,h⟩
    have hj (i : Fin N) : i.val = s.2.val+1 ↔ i=j := ⟨fun h => Fin.ext h, fun e => congrArg Fin.val e⟩
    simp only [kernel, step, if_pos h, hj]
    simp [ite_and, ite_mul, one_mul, zero_mul, j]
  · let j : Fin N := ⟨0,by have := s.2.isLt; omega⟩
    have hj (i : Fin N) : i.val = 0 ↔ i=j := ⟨fun h => Fin.ext h, fun e => congrArg Fin.val e⟩
    simp only [kernel, step, if_neg h, hj, mean]
    simp [ite_mul, zero_mul, j]

end MZ
#print axioms MZ.kernel_action
