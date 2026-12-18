import LLLWeyl

open scoped BigOperators
namespace LLLCharge
noncomputable section

/-- First-quantized one-body lift on n-particle coefficient functions.
The antisymmetric subspace supplies the fermionic sector. -/
def dGamma {I Orb : Type*} [Fintype I] [Fintype Orb] [DecidableEq I]
    (A : Matrix Orb Orb ℂ) (ψ : (I → Orb) → ℂ) (c : I → Orb) : ℂ :=
  ∑ i, ∑ o, A (c i) o * ψ (Function.update c i o)

def Antisymmetric {I Orb : Type*} [Fintype I] [DecidableEq I]
    (ψ : (I → Orb) → ℂ) : Prop :=
  ∀ (e : Equiv.Perm I) (x : I → Orb),
    ψ (x ∘ e) = (↑((Equiv.Perm.sign e : ℤˣ) : ℤ) : ℂ) * ψ x

theorem dGamma_diagonal {I Orb : Type*} [Fintype I] [Fintype Orb]
    [DecidableEq I] [DecidableEq Orb]
    (F : Orb → ℂ) (ψ : (I → Orb) → ℂ) (c : I → Orb) :
    dGamma (Matrix.diagonal F) ψ c = (∑ i, F (c i)) * ψ c := by
  unfold dGamma
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (c i)]
  · simp
  · intro j _ hj
    simp [Matrix.diagonal_apply,Ne.symm hj]
  · simp

theorem dGamma_add {I Orb : Type*} [Fintype I] [Fintype Orb] [DecidableEq I]
    (A B : Matrix Orb Orb ℂ) (ψ : (I → Orb) → ℂ) (c : I → Orb) :
    dGamma (A+B) ψ c = dGamma A ψ c + dGamma B ψ c := by
  simp [dGamma, add_mul, Finset.sum_add_distrib]

theorem dGamma_identity {I Orb : Type*} [Fintype I] [Fintype Orb]
    [DecidableEq I] [DecidableEq Orb]
    (ψ : (I → Orb) → ℂ) (c : I → Orb) :
    dGamma (1 : Matrix Orb Orb ℂ) ψ c = (Fintype.card I : ℂ) * ψ c := by
  rw [← Matrix.diagonal_one, dGamma_diagonal]
  simp

#print axioms dGamma_diagonal
#print axioms dGamma_identity
end
end LLLCharge
