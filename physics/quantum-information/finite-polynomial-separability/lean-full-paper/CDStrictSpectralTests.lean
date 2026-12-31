import CDBipPPTTests
import Mathlib.Analysis.Matrix.Order

open Polynomial Matrix Complex
open scoped BigOperators ComplexOrder
noncomputable section
namespace CDBipartite

theorem strict_psdTest {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian)
    (h : ∀ j < Fintype.card I, 0<MvPolynomial.eval (coords A) (psdTest j)) : A.PosDef := by
  have hz (j : ℕ) (hj : j<Fintype.card I) : 0<(((-A).charpoly).coeff j).re :=
    eval_psdTest A j ▸ h j hj
  have hp : A.PosSemidef := (hermitian_psd_charpoly_criterion A hA).mpr fun j hj=>(hz j hj).le
  apply hp.posDef_iff_isUnit.mpr
  have h0 := hz 0 Fintype.card_pos
  have hNZ : ((-A).charpoly.coeff 0) ≠ 0 := by
    intro hZ; have := congrArg Complex.re hZ; simp at this; linarith
  have hD : (-A).det ≠ 0 := by
    rw [det_eq_sign_charpoly_coeff]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) hNZ
  have hU : IsUnit (-A) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hD)
  simpa using hU.neg

theorem identity_psdTest_positive {I : Type*} [Fintype I] [DecidableEq I]
    (a : ℝ) (ha : 0<a) (j : ℕ) (hj : j<Fintype.card I) :
    0<MvPolynomial.eval (coords ((a:ℂ) • (1:Matrix I I ℂ))) (psdTest j) := by
  rw [eval_psdTest]
  have he : -((a:ℂ) • (1:Matrix I I ℂ)) = diagonal (fun _ : I => -(a:ℂ)) := by
    ext i k
    by_cases h : i=k <;> simp [h,Matrix.one_apply,Matrix.diagonal_apply]
  rw [he,charpoly_diagonal]
  simp only [map_neg,sub_neg_eq_add,Finset.prod_const,Finset.card_univ,coeff_X_add_C_pow]
  have h : 0 < ((Fintype.card I).choose j : ℝ) := by
    exact_mod_cast Nat.choose_pos hj.le
  simpa [← Complex.ofReal_pow] using mul_pos (pow_pos ha (Fintype.card I-j)) h

#print axioms strict_psdTest
#print axioms identity_psdTest_positive
end CDBipartite
