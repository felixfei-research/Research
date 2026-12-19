import LyonsTensorDev
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.Operator
namespace LyonsTransport

def matrixRe {k : ℕ} (A : Mat k) : Mat k :=
  fun a b => (A a b).re

def matrixIm {k : ℕ} (A : Mat k) : Mat k :=
  fun a b => (A a b).im

def realBlock {k : ℕ} (A : Mat k) :
    Matrix (Fin (k+1) ⊕ Fin (k+1)) (Fin (k+1) ⊕ Fin (k+1)) ℂ :=
  Matrix.fromBlocks (matrixRe A) (-matrixIm A) (matrixIm A) (matrixRe A)

theorem matrixRe_mul {k : ℕ} (A B : Mat k) :
    matrixRe (A*B) = matrixRe A * matrixRe B - matrixIm A * matrixIm B := by
  ext i j
  simp only [matrixRe, matrixIm, Matrix.mul_apply, Matrix.sub_apply,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.sum_sub_distrib]

theorem matrixIm_mul {k : ℕ} (A B : Mat k) :
    matrixIm (A*B) = matrixIm A * matrixRe B + matrixRe A * matrixIm B := by
  ext i j
  simp only [matrixRe, matrixIm, Matrix.mul_apply, Matrix.add_apply,
    Complex.im_sum, Complex.mul_im, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
    Finset.sum_add_distrib]
  rw [add_comm]

theorem realBlock_one (k : ℕ) : realBlock (1 : Mat k) = 1 := by
  have A : matrixRe (1 : Mat k) = 1 := by
    ext i j
    by_cases h : i=j <;> simp [matrixRe,Matrix.one_apply,h]
  have B : matrixIm (1 : Mat k) = 0 := by
    ext i j
    by_cases h : i=j <;> simp [matrixIm,Matrix.one_apply,h]
  simp [realBlock,A,B,Matrix.fromBlocks_one]

theorem realBlock_mul {k : ℕ} (A B : Mat k) :
    realBlock (A*B) = realBlock A * realBlock B := by
  rw [realBlock,realBlock,realBlock,Matrix.fromBlocks_multiply,matrixIm_mul,matrixRe_mul]
  simp only [Matrix.neg_mul,Matrix.mul_neg,sub_eq_add_neg,neg_add,add_comm]

theorem realBlock_real {k : ℕ} (A : Mat k) (p q : Fin (k+1) ⊕ Fin (k+1)) :
    (realBlock A p q).im = 0 := by
  cases p <;> cases q <;> simp [realBlock,matrixRe,matrixIm]

theorem realBlock_skew {k : ℕ} (A : Mat k) (hA : Aᴴ = -A) :
    (realBlock A)ᴴ = -realBlock A := by
  have hR (i j : Fin (k+1)) : (A j i).re = -(A i j).re := by
    simpa using congrArg (fun M : Mat k => (M i j).re) hA
  have hI (i j : Fin (k+1)) : (A j i).im = (A i j).im := by
    have h := congrArg (fun M : Mat k => (M i j).im) hA
    simpa using h
  ext (i | i) (j | j) <;>
    simp [realBlock,matrixRe,matrixIm,hR i j,hI i j]

abbrev doubleRank (k : ℕ) : ℕ := (k+1)+(k+1)-1

def realBlockIndex (k : ℕ) :
    Fin (k+1) ⊕ Fin (k+1) ≃ Fin (doubleRank k+1) :=
  finSumFinEquiv.trans (finCongr (by dsimp [doubleRank]; omega))

def realGenerator {k : ℕ} (A : Mat k) : Mat (doubleRank k) :=
  Matrix.reindex (realBlockIndex k) (realBlockIndex k) (realBlock A)

theorem realGenerator_one (k : ℕ) : realGenerator (1 : Mat k) = 1 := by
  change (Matrix.reindexAlgEquiv ℂ ℂ (realBlockIndex k)) (realBlock (1 : Mat k)) = _
  rw [realBlock_one,map_one]

theorem realGenerator_mul {k : ℕ} (A B : Mat k) :
    realGenerator (A*B) = realGenerator A*realGenerator B := by
  change (Matrix.reindexAlgEquiv ℂ ℂ (realBlockIndex k)) (realBlock (A*B)) = _
  rw [realBlock_mul,map_mul]
  rfl

theorem realGenerator_real {k : ℕ} (A : Mat k) (p q : Fin (doubleRank k+1)) :
    (realGenerator A p q).im = 0 := realBlock_real A _ _

theorem realGenerator_skew {k : ℕ} (A : Mat k) (hA : Aᴴ = -A) :
    (realGenerator A)ᴴ = -realGenerator A := by
  rw [realGenerator,Matrix.conjTranspose_reindex,realBlock_skew A hA]
  rfl

def reIdxL {k : ℕ} (a : Fin (k+1)) := realBlockIndex k (Sum.inl a)
def reIdxR {k : ℕ} (a : Fin (k+1)) := realBlockIndex k (Sum.inr a)

theorem real_complete_entry {k : ℕ} (A : Mat k) (a b : Fin (k+1)) :
    A a b = realGenerator A (reIdxL a) (reIdxL b) +
      Complex.I * realGenerator A (reIdxR a) (reIdxL b) := by
  simp [realGenerator,Matrix.reindex,Matrix.submatrix,realBlock,reIdxL,reIdxR,matrixRe,matrixIm]
  apply Complex.ext <;> simp

theorem word_realGenerator {d k : ℕ} (B : Fin d→Mat k) (w : List (Fin d)) :
    wordMatrix (fun i=>realGenerator (B i)) w = realGenerator (wordMatrix B w) := by
  induction w with
  | nil => simpa only [wordMatrix,List.map_nil,List.prod_nil] using (realGenerator_one k).symm
  | cons i w ih =>
    simp only [wordMatrix,List.map_cons,List.prod_cons] at *
    rw [ih, realGenerator_mul]

theorem matrixDev_real_completion {d k : ℕ} (B : Fin d→Mat k) (a b : Fin (k+1))
    (q : List (Fin d)→ℝ) (hq : entireWords q) (z : ℂ) :
    matrixDev B a b q z =
      matrixDev (fun i=>realGenerator (B i)) (reIdxL a) (reIdxL b) q z +
      Complex.I * matrixDev (fun i=>realGenerator (B i)) (reIdxR a) (reIdxL b) q z := by
  let C := fun i=>realGenerator (B i)
  rw [wordDev_tsum B a b q hq z,wordDev_tsum C (reIdxL a) (reIdxL b) q hq z,
    wordDev_tsum C (reIdxR a) (reIdxL b) q hq z]
  rw [← tsum_mul_left, ← (wordDev_summable C (reIdxL a) (reIdxL b) q hq z).tsum_add
    ((wordDev_summable C (reIdxR a) (reIdxL b) q hq z).mul_left _)]
  apply tsum_congr
  intro w
  rw [real_complete_entry (wordMatrix B w) a b]
  simp only [C,word_realGenerator]
  ring

end LyonsTransport
