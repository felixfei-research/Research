import LLLTensorBasis
open scoped BigOperators
namespace LLLCharge
noncomputable section
def tensorSlot {I O : Type*} [Fintype I] [DecidableEq I] [DecidableEq O]
    (A : Matrix O O ℂ) (i : I) :=
  tensorFamily (fun j => if j = i then A else 1)

theorem tensorSlot_mulVec {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    [DecidableEq O] (A : Matrix O O ℂ) (i : I) (ψ : (I → O) → ℂ) (x : I → O) :
    (tensorSlot A i).mulVec ψ x = ∑ o, A (x i) o * ψ (Function.update x i o) := by
  classical
  let E : O ↪ (I → O) := ⟨Function.update x i, fun a b h => by
     have e := congrFun h i
     simpa using e⟩
  unfold Matrix.mulVec dotProduct
  have H (o : O) : tensorSlot A i x (E o) = A (x i) o := by
    unfold tensorSlot tensorFamily
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have K : ∏ j ∈ Finset.univ.erase i, (if j = i then A else 1) (x j) (E o j) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hji := Finset.ne_of_mem_erase hj
      change (if j = i then A else 1) (x j) (Function.update x i o j) = 1
      simp [hji, Matrix.one_apply]
    rw [K]
    simp [E]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map E))]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun o _ => by change tensorSlot A i x (E o) * ψ (E o) = _; rw [H]; rfl)
  · intro y _ hy
    have h : ∃ j, j ≠ i ∧ y j ≠ x j := by
      by_contra! hc
      apply hy
      apply Finset.mem_map.mpr
      refine ⟨y i, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j=i
      · subst j; simp [E]
      · simp [E,Function.update,hj,hc j hj]
    obtain ⟨j,hji,hj⟩ := h
    have h0 : tensorSlot A i x y = 0 := by
      unfold tensorSlot tensorFamily
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [hji,Matrix.one_apply_ne (Ne.symm hj)]
    simp [h0]

def liftMatrix {I O : Type*} [Fintype I] [DecidableEq I] [DecidableEq O]
    (A : Matrix O O ℂ) : Matrix (I → O) (I → O) ℂ :=
  ∑ i : I, tensorSlot A i

theorem liftMatrix_mulVec {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    [DecidableEq O] (A : Matrix O O ℂ) (ψ : (I → O) → ℂ) (x : I → O) :
    (liftMatrix A).mulVec ψ x = dGamma A ψ x := by
  classical
  unfold liftMatrix
  rw [Matrix.sum_mulVec]
  simp only [Finset.sum_apply,tensorSlot_mulVec,dGamma]

theorem liftMatrix_covariance {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    [DecidableEq O] (W A : Matrix O O ℂ) (hW : W * W.conjTranspose = 1) :
    tensorFamily (fun _ : I => W) * liftMatrix A *
      (tensorFamily (fun _ : I => W)).conjTranspose =
    liftMatrix (W * A * W.conjTranspose) := by
  classical
  unfold liftMatrix
  rw [Matrix.mul_sum, Matrix.sum_mul, tensorFamily_conjTranspose]
  apply Finset.sum_congr rfl
  intro i _
  rw [tensorSlot,tensorFamily_mul,tensorFamily_mul,tensorSlot]
  congr 1
  funext j
  by_cases hj : j=i <;> simp [hj,hW]

theorem actual_dGamma_intertwines {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    [DecidableEq O] (W A : Matrix O O ℂ) (hW : W * W.conjTranspose = 1)
    (hW' : W.conjTranspose * W = 1) (ψ : (I → O) → ℂ) :
    dGamma (W * A * W.conjTranspose) ((tensorFamily (fun _ : I => W)).mulVec ψ) =
    (tensorFamily (fun _ : I => W)).mulVec (dGamma A ψ) := by
  classical
  let U := tensorFamily (fun _ : I => W)
  have H : U.conjTranspose * U = 1 := actual_tensor_unitary W hW'
  have hc : liftMatrix (W * A * W.conjTranspose) = U * liftMatrix A * U.conjTranspose :=
    (liftMatrix_covariance W A hW).symm
  funext x
  rw [← liftMatrix_mulVec, hc]
  have hv : dGamma A ψ = (liftMatrix A).mulVec ψ := funext (fun y => (liftMatrix_mulVec A ψ y).symm)
  rw [hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  rw [Matrix.mul_assoc (_ * _), H, Matrix.mul_one]

#print axioms actual_dGamma_intertwines
#print axioms liftMatrix_mulVec
#print axioms liftMatrix_covariance
end
end LLLCharge
