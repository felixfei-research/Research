import LLLAntisym

open scoped BigOperators
namespace LLLCharge
noncomputable section

def phaseProduct {I Orb : Type*} [Fintype I] (z : Orb → ℂ) (c : I → Orb) : ℂ :=
  ∏ i, z (c i)

def applyMonomial {I Orb : Type*} [Fintype I] (z : Orb → ℂ) (g : Equiv.Perm Orb)
    (ψ : (I → Orb) → ℂ) (c : I → Orb) : ℂ :=
  phaseProduct z c * ψ (g ∘ c)

theorem phaseProduct_update {I Orb : Type*} [Fintype I] [DecidableEq I]
    (z : Orb → ℂ) (c : I → Orb) (i : I) (b : Orb) :
    phaseProduct z (Function.update c i b) * z (c i) = phaseProduct z c * z b := by
  unfold phaseProduct
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have E : (∏ j ∈ Finset.univ.erase i, z (Function.update c i b j)) =
      ∏ j ∈ Finset.univ.erase i, z (c j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [E, Function.update_self]
  ring

theorem applyMonomial_antisymmetric {I Orb : Type*} [Fintype I] [DecidableEq I]
    (z : Orb → ℂ) (g : Equiv.Perm Orb) {ψ : (I → Orb) → ℂ} (hψ : Antisymmetric ψ) :
    Antisymmetric (applyMonomial z g ψ) := by
  intro e c
  have E : phaseProduct z (c ∘ e)=phaseProduct z c :=
    Equiv.prod_comp e (z ∘ c)
  unfold applyMonomial
  rw [E, show g ∘ (c ∘ e) = (g ∘ c) ∘ e by rfl, hψ e]
  ring

theorem magnetic_covariance {I Orb : Type*} [Fintype I] [Fintype Orb] [DecidableEq I]
    (z zi : Orb → ℂ) (hz : ∀ a, z a * zi a = 1)
    (g : Equiv.Perm Orb) (A : Matrix Orb Orb ℂ) (ψ : (I → Orb) → ℂ) (c : I → Orb) :
    dGamma (fun l r => z l * zi r * A (g l) (g r)) (applyMonomial z g ψ) c =
      applyMonomial z g (dGamma A ψ) c := by
  unfold applyMonomial
  rw [← dGamma_relabel g A ψ]
  unfold dGamma
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro o _
  have E := phaseProduct_update z c i o
  have H : z (c i) * zi o * phaseProduct z (Function.update c i o) = phaseProduct z c := calc
    _ = (phaseProduct z (Function.update c i o) * z (c i)) * zi o := by ring
    _ = _ := by rw [E,mul_assoc,hz,mul_one]
  calc
    _ = (z (c i) * zi o * phaseProduct z (Function.update c i o)) *
      (A (g (c i)) (g o) * ψ (g ∘ Function.update c i o)) := by ring
    _ = _ := by rw [H]

#print axioms applyMonomial_antisymmetric
#print axioms magnetic_covariance
end
end LLLCharge
