import LLLFixedNumber

open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem update_comp_perm {I Orb : Type*} [DecidableEq I]
    (c : I → Orb) (e : Equiv.Perm I) (i : I) (a : Orb) :
    Function.update (c ∘ e) i a = Function.update c (e i) a ∘ e := by
  funext j
  by_cases h : j=i
  · subst j
    simp
  · simp [Function.update_of_ne h, Function.update_of_ne (fun q => h (e.injective q)), Function.comp_def]

theorem dGamma_preserves_antisymmetry {I Orb : Type*}
    [Fintype I] [Fintype Orb] [DecidableEq I]
    (A : Matrix Orb Orb ℂ) {ψ : (I → Orb) → ℂ} (hψ : Antisymmetric ψ) :
    Antisymmetric (dGamma A ψ) := by
  intro e c
  unfold dGamma
  calc
    _ = ∑ i : I, ∑ o : Orb, (↑((Equiv.Perm.sign e : ℤˣ) : ℤ) : ℂ) *
        (A (c (e i)) o * ψ (Function.update c (e i) o)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro o _
      rw [update_comp_perm, hψ e]
      simp only [Function.comp_apply]
      ring
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      congr 1
      exact Equiv.sum_comp e fun i => ∑ o : Orb, A (c i) o * ψ (Function.update c i o)

theorem antisym_zero_of_collision {I Orb : Type*} [Fintype I] [DecidableEq I]
    {ψ : (I → Orb) → ℂ} (hψ : Antisymmetric ψ)
    (c : I → Orb) {i j : I} (hij : i ≠ j) (hc : c i = c j) : ψ c = 0 := by
  have he : c ∘ Equiv.swap i j = c := by
    funext k
    by_cases hi : k=i
    · subst k; simp [hc]
    by_cases hj : k=j
    · subst k; simp [hc]
    · simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have H := hψ (Equiv.swap i j) c
  rw [he, Equiv.Perm.sign_swap hij] at H
  norm_num at H
  linear_combination H / 2

/-- Weyl shifts act as a common permutation on all particle slots. -/
def orbitalShift {n : ℕ} (k : Fin (n+1)) : Equiv.Perm (Fin (n+1) × Fin 2) :=
  Equiv.prodCongr (Equiv.addRight k) (Equiv.refl _)

theorem equiv_update {I Orb : Type*} [DecidableEq I]
    (g : Equiv.Perm Orb) (x : I → Orb) (i : I) (a : Orb) :
    g ∘ Function.update x i a = Function.update (g ∘ x) i (g a) := by
  funext j
  by_cases h : j=i
  · subst j; simp
  · simp [Function.update_of_ne h, Function.comp_def]

theorem dGamma_relabel {I Orb : Type*} [Fintype I] [Fintype Orb] [DecidableEq I]
    (g : Equiv.Perm Orb) (A : Matrix Orb Orb ℂ) (ψ : (I → Orb) → ℂ) (x : I → Orb) :
    dGamma (fun l r => A (g l) (g r)) (fun c => ψ (g ∘ c)) x =
      dGamma A ψ (g ∘ x) := by
  unfold dGamma
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [equiv_update]
  exact Equiv.sum_comp g (fun o => A (g (x i)) o * ψ (Function.update (g ∘ x) i o))

#print axioms dGamma_preserves_antisymmetry
#print axioms antisym_zero_of_collision
#print axioms dGamma_relabel
end
end LLLCharge
