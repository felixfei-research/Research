import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

noncomputable section
open scoped BigOperators

namespace LJStacking

def shift {N : ℕ} (i : ZMod N) (m : ℕ) : ZMod N := i + (m : ZMod N)

@[simp] theorem shift_zero {N : ℕ} (i : ZMod N) : shift i 0 = i := by simp [shift]

theorem shift_add {N : ℕ} (i : ZMod N) (a b : ℕ) :
    shift (shift i a) b = shift i (a+b) := by
  simp [shift, Nat.cast_add, add_assoc]

def shiftPerm (N : ℕ) (m : ℕ) : ZMod N ≃ ZMod N where
  toFun i := shift i m
  invFun i := i - (m : ZMod N)
  left_inv i := by simp [shift]
  right_inv i := by simp [shift]

abbrev Registry (N : ℕ) := ZMod N → ZMod 3

def Admissible {N : ℕ} (s : Registry N) : Prop := ∀ i, s i ≠ s (shift i 1)

/-- The original flag is one exactly for an all-different ABC triple. -/
def flag {N : ℕ} (s : Registry N) (i : ZMod N) : ℝ :=
  if s i ≠ s (shift i 1) ∧ s (shift i 1) ≠ s (shift i 2) ∧ s i ≠ s (shift i 2) then 1 else 0

def equalLag {N : ℕ} (s : Registry N) (i : ZMod N) (m : ℕ) : ℝ :=
  if s i = s (shift i m) then 1 else 0

def HCP (m : ℕ) : ℝ := if m % 2 = 0 then 1 else 0
def FCC (m : ℕ) : ℝ := if m % 3 = 0 then 1 else 0

theorem flag_cases {N : ℕ} (s : Registry N) (i : ZMod N) :
    flag s i = 0 ∨ flag s i = 1 := by
  unfold flag
  split <;> simp

theorem flag_bounds {N : ℕ} (s : Registry N) (i : ZMod N) :
    0 ≤ flag s i ∧ flag s i ≤ 1 := by
  rcases flag_cases s i with h | h <;> rw [h] <;> norm_num

theorem equalLag_bounds {N : ℕ} (s : Registry N) (i : ZMod N) (m : ℕ) :
    0 ≤ equalLag s i m ∧ equalLag s i m ≤ 1 := by
  unfold equalLag
  split <;> norm_num

theorem flag_one_iff {N : ℕ} (s : Registry N) (hs : Admissible s) (i : ZMod N) :
    flag s i = 1 ↔ s i ≠ s (shift i 2) := by
  have h12 : s (shift i 1) ≠ s (shift i 2) := by
    simpa only [shift_add] using hs (shift i 1)
  simp [flag, hs i, h12]

theorem flag_zero_iff {N : ℕ} (s : Registry N) (hs : Admissible s) (i : ZMod N) :
    flag s i = 0 ↔ s i = s (shift i 2) := by
  have h12 : s (shift i 1) ≠ s (shift i 2) := by
    simpa only [shift_add] using hs (shift i 1)
  simp [flag, hs i, h12]

/-- An exhaustive, closed, three-registry identity. No numerical or oracle tactic is needed. -/
private theorem registry_lag3 : ∀ a b c d : ZMod 3,
    a ≠ b → b ≠ c → c ≠ d → (a = d ↔ a ≠ c ∧ b ≠ d) := by decide

theorem lag3_same_iff {N : ℕ} (s : Registry N) (hs : Admissible s) (i : ZMod N) :
    s i = s (shift i 3) ↔ flag s i = 1 ∧ flag s (shift i 1) = 1 := by
  have h12 : s (shift i 1) ≠ s (shift i 2) := by
    simpa only [shift_add] using hs (shift i 1)
  have h23 : s (shift i 2) ≠ s (shift i 3) := by
    simpa only [shift_add] using hs (shift i 2)
  rw [flag_one_iff s hs i, flag_one_iff s hs (shift i 1), shift_add]
  exact registry_lag3 _ _ _ _ (hs i) h12 h23

theorem equalLag_two {N : ℕ} (s : Registry N) (hs : Admissible s) (i : ZMod N) :
    equalLag s i 2 = 1 - flag s i := by
  by_cases h : s i = s (shift i 2)
  · have hk := (flag_zero_iff s hs i).2 h
    simp [equalLag, h, hk]
  · have hk := (flag_one_iff s hs i).2 h
    simp [equalLag, h, hk]

theorem equalLag_three {N : ℕ} (s : Registry N) (hs : Admissible s) (i : ZMod N) :
    equalLag s i 3 = flag s i * flag s (shift i 1) := by
  by_cases h : s i = s (shift i 3)
  · obtain ⟨ha, hb⟩ := (lag3_same_iff s hs i).1 h
    simp [equalLag, h, ha, hb]
  · rcases flag_cases s i with ha | ha
    · simp [equalLag, h, ha]
    · rcases flag_cases s (shift i 1) with hb | hb
      · simp [equalLag, h, hb]
      · exact (h ((lag3_same_iff s hs i).2 ⟨ha,hb⟩)).elim

/-- Exact HCP lag on a window with no all-different triples, including periodic repeats. -/
theorem equalLag_local_HCP {N : ℕ} (s : Registry N) (hs : Admissible s) (i : ZMod N) (m : ℕ)
    (h0 : ∀ j : ℕ, j+2 ≤ m → flag s (shift i j) = 0) :
    equalLag s i m = HCP m := by
  have P (l : ℕ) : l ≤ m → s (shift i l) = s (shift i (l % 2)) := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
        intro hl
        by_cases ht : l < 2
        · rw [Nat.mod_eq_of_lt ht]
        · let j := l - 2
          have hJ : j+2 = l := by dsimp only [j]; omega
          have hj : j < l := by omega
          have hrep := (flag_zero_iff s hs (shift i j)).1 (h0 j (by omega))
          have hrep' : s (shift i l) = s (shift i j) := by
            simpa only [shift_add, hJ] using hrep.symm
          rw [hrep', ih j hj (by omega)]
          have hmod : j % 2 = l % 2 := by omega
          rw [hmod]
  have h := P m le_rfl
  by_cases hm : m % 2 = 0
  · simp only [hm, shift_zero] at h
    simp [equalLag, HCP, hm, h]
  · have h1 : m % 2 = 1 := by omega
    rw [h1] at h
    simp [equalLag, HCP, hm, h, hs i]

/-- Exact FCC lag on a window where every triple is all-different. -/
theorem equalLag_local_FCC {N : ℕ} (s : Registry N) (hs : Admissible s) (i : ZMod N) (m : ℕ)
    (hm2 : 2 ≤ m) (h1 : ∀ j : ℕ, j+2 ≤ m → flag s (shift i j) = 1) :
    equalLag s i m = FCC m := by
  have P (l : ℕ) : l ≤ m → s (shift i l) = s (shift i (l % 3)) := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
        intro hl
        by_cases ht : l < 3
        · rw [Nat.mod_eq_of_lt ht]
        · let j := l - 3
          have hJ : j+3 = l := by dsimp only [j]; omega
          have hj : j < l := by omega
          have hap : flag s (shift (shift i j) 1) = 1 := by
            rw [shift_add]
            exact h1 (j+1) (by omega)
          have hrep := (lag3_same_iff s hs (shift i j)).2 ⟨h1 j (by omega), hap⟩
          have hrep' : s (shift i l) = s (shift i j) := by
            simpa only [shift_add, hJ] using hrep.symm
          rw [hrep', ih j hj (by omega)]
          have hmod : j % 3 = l % 3 := by omega
          rw [hmod]
  have h := P m le_rfl
  by_cases hm : m % 3 = 0
  · simp only [hm, shift_zero] at h
    simp [equalLag, FCC, hm, h]
  · by_cases hmod : m % 3 = 1
    · rw [hmod] at h
      simp [equalLag, FCC, hm, h, hs i]
    · have hm' : m % 3 = 2 := by omega
      rw [hm'] at h
      have hi : flag s i = 1 := by simpa only [shift_zero] using h1 0 (by omega)
      have hi' := (flag_one_iff s hs i).1 hi
      simp [equalLag, FCC, hm, h, hi']

end LJStacking
