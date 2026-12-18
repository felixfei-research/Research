import LyonsPublishedTransform
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

noncomputable section
namespace LyonsTransport
open Matrix Complex
open scoped BigOperators
variable {d : ℕ}

def letterPath (w : List (Fin d)) (a : Fin d) : Mat w.length := fun i j =>
  if (j:ℕ)=(i:ℕ)+1 ∧ w[(i:ℕ)]?=some a then 1
  else if (i:ℕ)=(j:ℕ)+1 ∧ w[(j:ℕ)]?=some a then -1 else 0

theorem letterPath_skew (w : List (Fin d)) (a : Fin d) :
    (letterPath w a)ᴴ = -letterPath w a := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, letterPath]
  by_cases h : (j:ℕ)=(i:ℕ)+1 ∧ w[(i:ℕ)]?=some a
  · have hh : ¬ ((i:ℕ)=(j:ℕ)+1 ∧ w[(j:ℕ)]?=some a) := fun x => by omega
    rw [if_neg hh,if_pos h,if_pos h]; simp
  · by_cases hh : (i:ℕ)=(j:ℕ)+1 ∧ w[(j:ℕ)]?=some a
    · rw [if_pos hh,if_neg h,if_pos hh]; simp
    · rw [if_neg hh,if_neg h,if_neg h,if_neg hh]; simp

theorem letterPath_no_forward_jump (w : List (Fin d)) (a : Fin d)
    (i j : Fin (w.length+1)) (h : (i:ℕ)+1 < j) : letterPath w a i j = 0 := by
  have hi : ¬ (j:ℕ)=(i:ℕ)+1 := by omega
  have hj : ¬ (i:ℕ)=(j:ℕ)+1 := by omega
  simp [letterPath,hi,hj]

theorem wordPath_no_forward_jump (w u : List (Fin d)) (i j : Fin (w.length+1))
    (h : (i:ℕ)+u.length < j) : wordMatrix (letterPath w) u i j = 0 := by
  induction u generalizing i j with
  | nil =>
    have hne : i≠j := by intro e; subst j; simp at h
    simp [wordMatrix,Matrix.one_apply_ne hne]
  | cons a u IH =>
    change (letterPath w a * wordMatrix (letterPath w) u) i j = 0
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hh : (i:ℕ)+1<k
    · rw [letterPath_no_forward_jump w a i k hh,zero_mul]
    · have h' : (k:ℕ)+u.length<j := by simp only [List.length_cons] at h; omega
      rw [IH k j h',mul_zero]

def followsPath (w : List (Fin d)) : ℕ → List (Fin d) → Prop
  | _, [] => True
  | n, a::u => w[n]?=some a ∧ followsPath w (n+1) u

instance (w : List (Fin d)) (i : ℕ) (u : List (Fin d)) : Decidable (followsPath w i u) := by
  induction u generalizing i with
  | nil => exact Decidable.isTrue trivial
  | cons a u IH => unfold followsPath; letI := IH (i+1); infer_instance

theorem wordPath_exact_forward (w u : List (Fin d)) (i j : Fin (w.length+1))
    (h : (j:ℕ)=(i:ℕ)+u.length) :
    wordMatrix (letterPath w) u i j = if followsPath w i u then 1 else 0 := by
  induction u generalizing i j with
  | nil =>
    have eq : i=j := Fin.ext (by simpa using h.symm)
    subst j
    simp [wordMatrix,followsPath]
  | cons a u IH =>
    simp only [List.length_cons] at h
    let k₀ : Fin (w.length+1) := ⟨(i:ℕ)+1, by have := j.isLt; omega⟩
    change (letterPath w a * wordMatrix (letterPath w) u) i j = _
    rw [Matrix.mul_apply,Finset.sum_eq_single k₀]
    · have hk : (j:ℕ)=(k₀:ℕ)+u.length := by dsimp [k₀]; omega
      rw [IH k₀ j hk]
      have hn : ¬ (i:ℕ)=(k₀:ℕ)+1 := by dsimp [k₀]; omega
      by_cases ha : w[(i:ℕ)]?=some a <;> by_cases hb : followsPath w (i.val+1) u <;>
        simp [letterPath,followsPath,k₀,hn,ha,hb]
    · intro k _ hn
      by_cases hlt : (i:ℕ)+1 < k
      · rw [letterPath_no_forward_jump w a i k hlt,zero_mul]
      · have hne : (k:ℕ) ≠ (i:ℕ)+1 := fun H => hn (Fin.ext H)
        have hc : (k:ℕ)+u.length < j := by omega
        rw [wordPath_no_forward_jump w u k j hc,mul_zero]
    · simp

#print axioms letterPath_skew
#print axioms wordPath_exact_forward

theorem followsPath_cons_shift (a : Fin d) (w u : List (Fin d)) (j : ℕ) :
    followsPath (a::w) (j+1) u ↔ followsPath w j u := by
  induction u generalizing j with
  | nil => simp [followsPath]
  | cons b u IH => simp [followsPath,IH]

theorem followsPath_zero_iff (w u : List (Fin d)) (h : u.length=w.length) :
    followsPath w 0 u ↔ u=w := by
  induction w generalizing u with
  | nil => have : u=[] := List.length_eq_zero_iff.mp h; subst u; simp [followsPath]
  | cons a w IH =>
    cases u with
    | nil => simp at h
    | cons b u =>
      have h' : u.length=w.length := by simpa using h
      simp [followsPath, followsPath_cons_shift, IH u h', eq_comm]

theorem word_detector (w : List (Fin d)) (q : List (Fin d)→ℝ) :
    matrixCoeff (letterPath w) 0 (Fin.last _) q w.length = (q w : ℂ) := by
  classical
  let v : Fin w.length→Fin d := fun j => w[j.val]
  have hv : List.ofFn v=w := by
    apply List.ext_getElem
    · simp
    · intro n hn h'n
      simp [v]
  unfold matrixCoeff
  rw [Finset.sum_eq_single v]
  · rw [wordPath_exact_forward _ _ _ _ (by simp),hv]
    change (if followsPath w 0 w then (1:ℂ) else 0) * _ = _
    rw [if_pos ((followsPath_zero_iff w w rfl).mpr rfl),one_mul]
  · intro u _ hn
    rw [wordPath_exact_forward _ _ _ _ (by simp)]
    have hn' : List.ofFn u ≠ w := by
      intro eq
      apply hn
      exact List.ofFn_injective (eq.trans hv.symm)
    change (if followsPath w 0 (List.ofFn u) then (1:ℂ) else 0) * _ = 0
    rw [if_neg (fun hh => hn' ((followsPath_zero_iff _ _ (by simp)).mp hh)),zero_mul]
  · simp

#print axioms word_detector
end LyonsTransport
