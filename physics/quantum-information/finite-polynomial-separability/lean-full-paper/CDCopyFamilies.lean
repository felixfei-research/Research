import CDCopyWitness

open Matrix Complex
open scoped BigOperators
noncomputable section
namespace CDBipartite

theorem finite_copy_witness_false_positive (r s : ℕ) (h : 2<r*s)
    {I : Type*} [Fintype I] (k : I→ℕ)
    (W : ∀ j : I, Matrix (Fin (k j)→PairIdx r s) (Fin (k j)→PairIdx r s) ℂ)
    (hNec : ∀ A∈sep r s,∀ j,0≤(W j * copyPower (k j) A).trace.re) :
    ∃ A : Matrix (PairIdx r s) (PairIdx r s) ℂ, density A ∧ A∉sep r s ∧
      ∀ j,0≤(W j * copyPower (k j) A).trace.re := by
  let p (j : I) := copyWitnessPoly (k j) (W j)
  have hp (A : Matrix (PairIdx r s) (PairIdx r s) ℂ) (j : I) :
      MvPolynomial.eval (coords A) (p j) = (W j * copyPower (k j) A).trace.re :=
    eval_copyWitnessPoly (k j) (W j) A
  obtain ⟨A,hA,hn,hpass⟩ := necessary_tests_false_positive r s h p
    (fun A hA j=> (hp A j).symm ▸ hNec A hA j)
  exact ⟨A,hA,hn,fun j=>hp A j ▸ hpass j⟩

theorem no_finite_complete_copy_witnesses (r s : ℕ) (h : 2<r*s)
    {I : Type*} [Fintype I] (k : I→ℕ)
    (W : ∀ j : I, Matrix (Fin (k j)→PairIdx r s) (Fin (k j)→PairIdx r s) ℂ)
    (hNec : ∀ A∈sep r s,∀ j,0≤(W j * copyPower (k j) A).trace.re) :
    ¬∀ A : Matrix (PairIdx r s) (PairIdx r s) ℂ, density A →
      (A∈sep r s ↔ ∀ j,0≤(W j*copyPower (k j) A).trace.re) := by
  intro H
  obtain ⟨A,hA,hn,hp⟩ := finite_copy_witness_false_positive r s h k W hNec
  exact hn ((H A hA).mpr hp)

#print axioms finite_copy_witness_false_positive
#print axioms no_finite_complete_copy_witnesses
end CDBipartite
