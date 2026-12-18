import CDBipPPTTests
import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ

open Matrix Complex MvPolynomial
open scoped BigOperators
noncomputable section
namespace CDBipartite

theorem realpart_homogeneous {I : Type*} {q : MvPolynomial I ℂ} {d : ℕ}
    (h : q.IsHomogeneous d) : (rePoly q).IsHomogeneous d := by
  unfold rePoly
  apply IsHomogeneous.sum _ _ _
  intro i hi
  have hD := h (MvPolynomial.mem_support_iff.mp hi)
  exact isHomogeneous_monomial _ ((congrFun Finsupp.degree_eq_weight_one i).trans hD)

theorem generic_charpoly_homogeneous {I : Type*} [Fintype I] [DecidableEq I]
    (j d : ℕ) (hjd : j+d=Fintype.card I) :
    (((-genericMat I).charpoly).coeff j).IsHomogeneous d := by
  let Xs := fun a : I×I => -(genericMat I a.1 a.2)
  have hEval : ((Matrix.charpoly.univ ℂ I).coeff j).eval₂ MvPolynomial.C Xs =
      ((-genericMat I).charpoly).coeff j := by
    exact Matrix.charpoly.univ_coeff_eval₂Hom I MvPolynomial.C Xs j
  rw [←hEval,←one_mul d]
  apply (Matrix.charpoly.univ_coeff_isHomogeneous ℂ I j d hjd).eval₂
  · exact fun r=>MvPolynomial.isHomogeneous_C _ _
  · intro a
    exact ((MvPolynomial.isHomogeneous_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _)).neg

theorem psdTest_homogeneous {I : Type*} [Fintype I] [DecidableEq I]
    (j d : ℕ) (hjd : j+d=Fintype.card I) :
    (psdTest (I:=I) j).IsHomogeneous d :=
  realpart_homogeneous (generic_charpoly_homogeneous j d hjd)

theorem pptTests_homogeneous {r s : ℕ} {p : MvPolynomial (MatrixCoord (PairIdx r s)) ℝ}
    (hp : p∈pptTests r s) : ∃ d, p.IsHomogeneous d := by
  rcases Finset.mem_union.mp hp with hp|hp
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    have hj' := Finset.mem_range.mp hj
    exact ⟨Fintype.card (PairIdx r s)-j,psdTest_homogeneous j (Fintype.card (PairIdx r s)-j) (by omega)⟩
  · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    have hj' := Finset.mem_range.mp hj
    exact ⟨Fintype.card (PairIdx r s)-j,(psdTest_homogeneous j (Fintype.card (PairIdx r s)-j) (by omega)).rename_isHomogeneous⟩

#print axioms pptTests_homogeneous
end CDBipartite
