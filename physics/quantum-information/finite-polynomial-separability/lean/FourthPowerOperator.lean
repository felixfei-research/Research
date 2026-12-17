import SevenMomentStability
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.LinearCombination

namespace ChenDokovic
open scoped BigOperators Matrix

noncomputable def binomialScale (j : Fin 5) : ℝ := Real.sqrt ((4).choose j.val)

private theorem binomialScale_pos (j : Fin 5) : 0 < binomialScale j := by
  apply Real.sqrt_pos.mpr
  exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ j.isLt)

/-- Coordinates of the normalized symmetric fourth tensor power of the
qubit vector in the orthonormal binomially normalized basis. -/
noncomputable def fourthVector (i : Fin 7) (j : Fin 5) : ℂ :=
  ((northMass i)^2 * binomialScale j : ℝ) * qubitChart i ^ j.val

/-- The actual seven-atom averaged operator on the symmetric fourth power. -/
noncomputable def sevenAtomOperator : Matrix (Fin 5) (Fin 5) ℂ :=
  fun j k => (∑ i : Fin 7, fourthVector i j * (starRingEnd ℂ) (fourthVector i k)) / 7

theorem sevenAtomOperator_hermitian : sevenAtomOperator.IsHermitian := by
  ext j k
  simp only [Matrix.conjTranspose_apply,sevenAtomOperator,RCLike.star_def]
  rw [map_div₀ (starRingEnd ℂ), Complex.conj_ofNat, map_sum]
  apply congrArg (fun z : ℂ => z / 7)
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

noncomputable def coeffFromVector (v : Fin 5 → ℂ) : FourthDual :=
  fun j => (binomialScale j : ℂ) * (starRingEnd ℂ) (v j)

theorem coeffFromVector_nonzero (v : Fin 5 → ℂ) (hv : v ≠ 0) :
    coeffFromVector v ≠ 0 := by
  intro h
  apply hv
  funext j
  have hh := congrFun h j
  change (binomialScale j : ℂ) * (starRingEnd ℂ) (v j) = 0 at hh
  rcases mul_eq_zero.mp hh with he|he
  · exact False.elim ((binomialScale_pos j).ne' (Complex.ofReal_eq_zero.mp he))
  · exact (map_eq_zero (starRingEnd ℂ)).mp he

theorem fourthVector_inner_formula (v : Fin 5 → ℂ) (i : Fin 7) :
    (∑ j : Fin 5, (starRingEnd ℂ) (v j) * fourthVector i j) =
      (((northMass i)^2 : ℝ) : ℂ) * (coeffPoly (coeffFromVector v)).eval (qubitChart i) := by
  have he (w : ℂ) :
      (coeffPoly (coeffFromVector v)).eval w =
        ∑ j : Fin 5, coeffFromVector v j * w ^ j.val := by
    simp [coeffPoly,Polynomial.eval_finset_sum]
  rw [he,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [fourthVector,coeffFromVector,Complex.ofReal_mul]
  ring

/-- Strict positivity of the seven-atom average tested on nonzero vectors
in the actual orthonormal symmetric-power coordinates. -/
theorem symmetric_fourth_gram_strict (v : Fin 5 → ℂ) (hv : v ≠ 0) :
    0 < (∑ i : Fin 7,
      Complex.normSq (∑ j : Fin 5, (starRingEnd ℂ) (v j) * fourthVector i j)) / 7 := by
  have h := baseQuadratic_pos (coeffFromVector v) (coeffFromVector_nonzero v hv)
  unfold baseQuadratic gramForm at h
  simp_rw [fourthVector_inner_formula,Complex.normSq_mul,Complex.normSq_ofReal]
  rw [Finset.sum_div]
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  unfold gramWeight northMass
  ring

#print axioms sevenAtomOperator_hermitian
#print axioms symmetric_fourth_gram_strict
end ChenDokovic

namespace ChenDokovic
open scoped BigOperators Matrix

noncomputable def operatorValue (v : Fin 5 → ℂ) : ℂ :=
  ∑ j : Fin 5, ∑ k : Fin 5,
    (starRingEnd ℂ) (v j) * sevenAtomOperator j k * v k

local notation "cc" => (starRingEnd ℂ)

/-- The operator's quadratic pairing is exactly the average of genuine
squared overlaps, rather than only an isomorphic positive quadratic form. -/
theorem sevenAtomOperator_value (v : Fin 5 → ℂ) :
    operatorValue v =
      ((∑ i : Fin 7,
        Complex.normSq (∑ j : Fin 5, cc (v j) * fourthVector i j)) / 7 : ℝ) := by
  let F := fun (i : Fin 7) (j k : Fin 5) =>
    cc (v j) * (fourthVector i j * cc (fourthVector i k)) * v k
  have h₁ : operatorValue v =
      ∑ j : Fin 5, ∑ k : Fin 5, ∑ i : Fin 7, F i j k / 7 := by
    unfold operatorValue sevenAtomOperator
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [F]
    ring
  have h₂ : ∑ j : Fin 5, ∑ k : Fin 5, ∑ i : Fin 7, F i j k / 7 =
      ∑ i : Fin 7, ∑ j : Fin 5, ∑ k : Fin 5, F i j k / 7 := by
    calc
      _ = ∑ j : Fin 5, ∑ i : Fin 7, ∑ k : Fin 5, F i j k / 7 := by
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  have h₃ (i : Fin 7) :
      (∑ j : Fin 5, ∑ k : Fin 5, F i j k / 7) =
        (Complex.normSq (∑ j : Fin 5, cc (v j) * fourthVector i j) : ℂ) / 7 := by
    let w := ∑ j : Fin 5, cc (v j) * fourthVector i j
    have hw : cc w = ∑ k : Fin 5, cc (fourthVector i k) * v k := by
      unfold w
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul]
      simp [mul_comm]
    rw [show (∑ j : Fin 5, cc (v j) * fourthVector i j)=w from rfl,
      Complex.normSq_eq_conj_mul_self, hw]
    dsimp [w]
    simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    unfold F
    ring
  rw [h₁,h₂]
  simp_rw [h₃]
  rw [← Finset.sum_div]
  push_cast
  norm_num

theorem sevenAtomOperator_pos (v : Fin 5 → ℂ) (hv : v ≠ 0) :
    0 < (operatorValue v).re := by
  rw [sevenAtomOperator_value,Complex.ofReal_re]
  exact symmetric_fourth_gram_strict v hv

#print axioms sevenAtomOperator_value
#print axioms sevenAtomOperator_pos
end ChenDokovic
