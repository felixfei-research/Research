import NilpotentTrace

namespace GinibreWall
open Matrix

noncomputable def letter (n : ℕ) (up : Bool) : Matrix (Fin n) (Fin n) ℂ :=
  if up then shift n else (shift n).conjTranspose

def displacement : List Bool → ℤ
  | [] => 0
  | b :: w => (if b then 1 else -1) + displacement w

noncomputable def shiftWord (n : ℕ) : List Bool → Matrix (Fin n) (Fin n) ℂ
  | [] => 1
  | b :: w => letter n b * shiftWord n w

theorem letter_support {n : ℕ} (b : Bool) (i j : Fin n)
    (h : letter n b i j ≠ 0) :
    (j.val : ℤ) = (i.val : ℤ) + (if b then 1 else -1) := by
  cases b
  · simp only [letter, Bool.false_eq_true, if_false, Matrix.conjTranspose_apply] at h
    have hji : i.val = j.val + 1 := by
      by_contra hne
      simp [shift, hne] at h
    simp only [Bool.false_eq_true, if_false]
    omega
  · simp only [letter, Bool.true_eq, if_true] at h
    have hij : j.val = i.val + 1 := by
      by_contra hne
      simp [shift, hne] at h
    simp only [Bool.true_eq, if_true]
    omega

theorem shiftWord_support {n : ℕ} (w : List Bool) (i j : Fin n)
    (h : shiftWord n w i j ≠ 0) :
    (j.val : ℤ) = (i.val : ℤ) + displacement w := by
  induction w generalizing i with
  | nil =>
    by_cases h' : i = j
    · subst j
      simp [displacement]
    · simp [shiftWord, Matrix.one_apply, h'] at h
  | cons b w ih =>
    have hex : ∃ k : Fin n, letter n b i k * shiftWord n w k j ≠ 0 := by
      by_contra hn
      push_neg at hn
      simp [shiftWord, Matrix.mul_apply, hn] at h
    obtain ⟨k,hk⟩ := hex
    have a := letter_support b i k (left_ne_zero_of_mul hk)
    have c := ih k (right_ne_zero_of_mul hk)
    simp only [displacement]
    omega

/-- A word with unequal numbers of the two shifts has exactly zero trace
in every finite Hermite compression. -/
theorem shiftWord_trace_of_unbalanced (n : ℕ) (w : List Bool)
    (h : displacement w ≠ 0) : (shiftWord n w).trace = 0 := by
  unfold Matrix.trace
  apply Finset.sum_eq_zero
  intro i hi
  by_contra hn
  have he := shiftWord_support w i i hn
  omega

def step (b : Bool) : ℤ := if b then 1 else -1

/-- The true truncated Hermite path product, starting from integer level i. -/
noncomputable def wordWeight (n : ℕ) (i : ℤ) : List Bool → ℂ
  | [] => 1
  | b :: w =>
    let k := i + step b
    if 0 ≤ k ∧ k < n then
      (Real.sqrt (2 * (max i k : ℤ) / n) : ℝ) * wordWeight n k w
    else 0

theorem shiftWord_entry {n : ℕ} (w : List Bool) (i j : Fin n) :
    shiftWord n w i j =
      if (j.val : ℤ) = (i.val : ℤ) + displacement w then wordWeight n i.val w else 0 := by
  by_cases he : (j.val : ℤ) = (i.val : ℤ) + displacement w
  · rw [if_pos he]
    induction w generalizing i with
    | nil =>
      have e : i = j := Fin.ext (by simp [displacement] at he; omega)
      subst j
      simp [wordWeight, shiftWord]
    | cons b w ih =>
      let k : ℤ := (i.val : ℤ) + step b
      have hloc {l : Fin n} (hh : (l.val : ℤ) ≠ k) : letter n b i l = 0 :=
        not_not.mp (fun ha => hh (letter_support b i l ha))
      have hkj : (j.val : ℤ) = k + displacement w := by
        simp only [k, step, displacement] at *
        omega
      by_cases hk : 0 ≤ k ∧ k < n
      · let l : Fin n := ⟨k.toNat, by omega⟩
        have hl : (l.val : ℤ) = k := by dsimp [l]; omega
        have hletter : letter n b i l = (Real.sqrt (2 * (max (i.val : ℤ) k : ℤ) / n) : ℝ) := by
          cases b
          · have h1 : i.val = l.val + 1 := by simp [k,step] at hl; omega
            have h2 : max (i.val : ℤ) k = i.val := by simp [k,step]
            rw [h2]
            simp [letter, shift, h1]
          · have h1 : l.val = i.val + 1 := by simp [k,step] at hl; omega
            have h2 : max (i.val : ℤ) k = k := by simp [k,step]
            simp [letter, shift, h1, h2, ← hl]
        have hrow : shiftWord n (b :: w) i j = letter n b i l * shiftWord n w l j := by
          rw [shiftWord, Matrix.mul_apply]
          refine Finset.sum_eq_single l (fun q _ hq => ?_) (by simp)
          have hnq : (q.val : ℤ) ≠ k := by
            intro hh
            apply hq
            exact Fin.ext (by omega)
          rw [hloc hnq, zero_mul]
        rw [hrow,hletter,ih l (by simpa only [hl] using hkj), hl]
        simp [wordWeight, k, show 0 ≤ (i.val : ℤ) + step b ∧ (i.val : ℤ) + step b < n from hk]
      · have hx (l : Fin n) : (l.val : ℤ) ≠ k := by
          intro heq
          have hl := l.isLt
          omega
        simp [shiftWord, Matrix.mul_apply, hloc (hx _), wordWeight, k, hk]
  · rw [if_neg he]
    exact not_not.mp (fun hn => he (shiftWord_support w i j hn))

theorem shiftWord_trace_of_balanced (n : ℕ) (w : List Bool) (h : displacement w = 0) :
    (shiftWord n w).trace = ∑ i : Fin n, wordWeight n i.val w := by
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i hi
  simp [shiftWord_entry, h]

#print axioms shiftWord_trace_of_unbalanced
#print axioms shiftWord_trace_of_balanced
end GinibreWall
