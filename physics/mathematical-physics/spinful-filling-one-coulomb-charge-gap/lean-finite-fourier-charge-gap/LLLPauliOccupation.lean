import LLLCoulombManyBodyUpper
import IntegerOccupation
open scoped BigOperators
namespace LLLCharge
noncomputable section

def occupation {m : ℕ} {I : Type*} [Fintype I]
    (x : I → spinOrb m) (j : Fin (m+1)) : ℕ :=
  (Finset.univ.filter (fun i => (x i).1=j)).card

theorem occupation_le_two {m : ℕ} {I : Type*} [Fintype I]
    {x : I → spinOrb m} (hx : Function.Injective x) (j : Fin (m+1)) :
    occupation x j ≤ 2 := by
  classical
  let E : {i : I // (x i).1=j} → Fin 2 := fun i => (x i.val).2
  have he : Function.Injective E := by
    intro i k h
    apply Subtype.ext
    apply hx
    exact Prod.ext (i.property.trans k.property.symm) h
  have H := Fintype.card_le_of_injective E he
  simpa [occupation,Fintype.card_subtype] using H

theorem antisym_support_injective {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ψ : (I → spinOrb m) → ℂ} (hψ : Antisymmetric ψ) {x : I → spinOrb m}
    (h : ψ x ≠ 0) : Function.Injective x := by
  intro i j hij
  by_contra hn
  exact h (antisym_zero_of_collision hψ x hn hij)

def PauliDigit {m : ℕ} {I : Type*} [Fintype I] (x : I → spinOrb m) (J j : ℕ) : ℝ :=
  if h : j < m+1 then
    if j < J then (occupation x ⟨j,h⟩ : ℝ) - 1 else 0
  else 0

theorem PauliDigit_values {m : ℕ} {I : Type*} [Fintype I] {x : I → spinOrb m}
    (hx : Function.Injective x) (J j : ℕ) :
    PauliDigit x J j = -1 ∨ PauliDigit x J j = 0 ∨ PauliDigit x J j = 1 := by
  unfold PauliDigit
  split
  · rename_i h
    split
    · have H := occupation_le_two hx ⟨j,h⟩
      interval_cases occupation x ⟨j,h⟩ <;> norm_num
    · simp
  · simp

theorem actual_Pauli_weighted_detector {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    {ψ : (I → spinOrb m) → ℂ} (hψ : Antisymmetric ψ) {x : I → spinOrb m}
    (h : ψ x ≠ 0) (J : ℕ) {r : ℝ} (hr : 0<r) (hr' : r<1/2) :
    |∑ j ∈ Finset.range (m+1), r^(2*j)*PauliDigit x J j| ≤
      ((1-r)^2/((1-r^2)*(1-2*r)^2)) *
        (∑ j ∈ Finset.range (m+1), r^j*PauliDigit x J j)^2 := by
  apply IntegerOccupation.detector r hr hr'
  intro j _
  exact PauliDigit_values (antisym_support_injective hψ h) J j

#print axioms actual_Pauli_weighted_detector
end
end LLLCharge
