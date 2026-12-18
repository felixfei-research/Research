import LLLConjugateDetector
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
namespace LLLCharge
noncomputable section

theorem magneticWeyl_adjoint {n : ℕ} (j k : Fin (n+1)) :
    (magneticWeyl j k).conjTranspose = magneticWeylInverse j k := by
  ext l r
  by_cases h : l=r+k
  · simp [magneticWeyl,magneticWeylInverse,Matrix.conjTranspose_apply,h,← starRingEnd_apply,conj_char]
  · simp [magneticWeyl,magneticWeylInverse,Matrix.conjTranspose_apply,h]

theorem conjugation_shift {n : ℕ} (j k : Fin (n+1))
    (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    magneticWeyl j k * A * (magneticWeyl j k).conjTranspose = shifted A j k := by
  rw [magneticWeyl_adjoint]
  exact funext (fun l => funext (actual_matrix_conjugation j k A l))

theorem magneticWeyl_right_unitary {n : ℕ} (j k : Fin (n+1)) :
    magneticWeyl j k * (magneticWeyl j k).conjTranspose = 1 := by
  have H := conjugation_shift j k 1
  rw [Matrix.mul_one] at H
  rw [H]
  ext l r
  by_cases h : l=r
  · subst r
    simp [shifted,char_zero]
  · have h' : l+k ≠ r+k := fun hc => h (add_right_cancel hc)
    simp [shifted,Matrix.one_apply,h,h']

theorem magneticWeyl_left_unitary {n : ℕ} (j k : Fin (n+1)) :
    (magneticWeyl j k).conjTranspose * magneticWeyl j k = 1 := by
  exact Matrix.mul_eq_one_comm.mp (magneticWeyl_right_unitary j k)

#print axioms magneticWeyl_left_unitary
end
end LLLCharge
