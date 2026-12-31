import CDCopyFamilies

open Matrix Complex
open scoped BigOperators
noncomputable section
namespace CDBipartite

def copyPass {r s : ℕ} {I : Type*} (k : I→ℕ)
    (W : ∀ j : I, Matrix (Fin (k j)→PairIdx r s) (Fin (k j)→PairIdx r s) ℂ)
    (A : Matrix (PairIdx r s) (PairIdx r s) ℂ) : I→Bool :=
  fun j => @decide (0≤(W j * copyPower (k j) A).trace.re) (Classical.propDecidable _)

theorem copyPass_eq_polynomial {r s : ℕ} {I : Type*} (k : I→ℕ)
    (W : ∀ j : I, Matrix (Fin (k j)→PairIdx r s) (Fin (k j)→PairIdx r s) ℂ)
    (A : Matrix (PairIdx r s) (PairIdx r s) ℂ) :
    copyPass k W A = witnessPass (fun j=>copyWitnessPoly (k j) (W j)) A := by
  funext j
  simp only [copyPass,witnessPass,eval_copyWitnessPoly]

theorem no_finite_copy_boolean (r s : ℕ) (h : 2<r*s)
    {I : Type*} [Fintype I] (k : I→ℕ)
    (W : ∀ j : I, Matrix (Fin (k j)→PairIdx r s) (Fin (k j)→PairIdx r s) ℂ)
    (hNec : ∀ A∈sep r s,∀ j,0≤(W j * copyPower (k j) A).trace.re)
    (D : (I→Bool)→Bool) :
    ¬∀ A : Matrix (PairIdx r s) (PairIdx r s) ℂ, density A →
      (D (copyPass k W A)=true ↔ A∈sep r s) := by
  intro H
  have hN (A : Matrix (PairIdx r s) (PairIdx r s) ℂ) (hA : A∈sep r s) (j : I) :
      0≤MvPolynomial.eval (coords A) (copyWitnessPoly (k j) (W j)) := by
    rw [eval_copyWitnessPoly]
    exact hNec A hA j
  apply finite_necessary_no_boolean r s h (fun j=>copyWitnessPoly (k j) (W j)) hN D
  intro A hA
  rw [←copyPass_eq_polynomial]
  exact H A hA

#print axioms no_finite_copy_boolean
end CDBipartite
