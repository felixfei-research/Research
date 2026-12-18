import LLLDetectorRepair
import LLLGauge
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped BigOperators
namespace LLLCharge
noncomputable section

def tensorFamily {I O : Type*} [Fintype I] (A : I → Matrix O O ℂ) :
    Matrix (I → O) (I → O) ℂ := fun u v => ∏ i, A i (u i) (v i)

theorem tensorFamily_mul {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    (A B : I → Matrix O O ℂ) :
    tensorFamily A * tensorFamily B = tensorFamily (fun i => A i * B i) := by
  classical
  ext u v
  unfold tensorFamily
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum]
  congr 1
  funext x
  rw [Finset.prod_mul_distrib]

theorem tensorFamily_one {I O : Type*} [Fintype I] [DecidableEq O]
    [Fintype O] :
    tensorFamily (fun _ : I => (1 : Matrix O O ℂ)) = 1 := by
  classical
  ext u v
  unfold tensorFamily
  by_cases h : u=v
  · subst v
    simp
  · have E : ∃ i, u i ≠ v i := by
      by_contra! hn
      exact h (funext hn)
    obtain ⟨i,hi⟩ := E
    rw [Matrix.one_apply_ne h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact Matrix.one_apply_ne hi

theorem tensorFamily_conjTranspose {I O : Type*} [Fintype I]
    (A : I → Matrix O O ℂ) : (tensorFamily A).conjTranspose =
      tensorFamily (fun i => (A i).conjTranspose) := by
  ext u v
  unfold tensorFamily
  simp only [Matrix.conjTranspose_apply,← starRingEnd_apply,map_prod]

theorem actual_tensor_unitary {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (A : Matrix O O ℂ) (hA : A.conjTranspose * A = 1) :
    (tensorFamily (fun _ : I => A)).conjTranspose * tensorFamily (fun _ : I => A) = 1 := by
  rw [tensorFamily_conjTranspose,tensorFamily_mul]
  simp only [hA,tensorFamily_one]

theorem actual_tensor_preserves_antisym {I O : Type*} [Fintype I] [Fintype O]
    [DecidableEq I] (A : Matrix O O ℂ) {ψ : (I → O) → ℂ} (hψ : Antisymmetric ψ) :
    Antisymmetric ((tensorFamily (fun _ : I => A)).mulVec ψ) := by
  classical
  intro e x
  let F : (I → O) ≃ (I → O) :=
    { toFun := fun c => c ∘ e
      invFun := fun c => c ∘ e.symm
      left_inv := by intro c; funext i; simp [Function.comp_def]
      right_inv := by intro c; funext i; simp [Function.comp_def] }
  unfold Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp F (fun c => tensorFamily (fun _ : I => A) (x ∘ e) c * ψ c)]
  have H (c : I → O) :
      tensorFamily (fun _ : I => A) (x ∘ e) (F c) = tensorFamily (fun _ : I => A) x c :=
    Equiv.prod_comp e (fun i => A (x i) (c i))
  simp_rw [H,show ∀ c, ψ (F c) = (↑((Equiv.Perm.sign e : ℤˣ) : ℤ) : ℂ) * ψ c
    from fun c => hψ e c,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

#print axioms actual_tensor_unitary
#print axioms actual_tensor_preserves_antisym
end
end LLLCharge
