import LLLDiagonalExpectation
open scoped BigOperators
namespace LLLCharge
noncomputable section

theorem spinMatrix_conjTranspose {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    (spinMatrix A).conjTranspose = spinMatrix A.conjTranspose := by
  ext i j
  by_cases h : i.2=j.2 <;> simp [spinMatrix,Matrix.conjTranspose_apply,h,eq_comm]

theorem spinMatrix_mul {n : ℕ} (A B : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) :
    spinMatrix (A*B) = spinMatrix A * spinMatrix B := by
  classical
  ext i j
  rw [Matrix.mul_apply]
  change (if i.2=j.2 then (A*B) i.1 j.1 else 0) =
    ∑ o : Fin (n+1) × Fin 2, (if i.2=o.2 then A i.1 o.1 else 0) *
      (if o.2=j.2 then B o.1 j.1 else 0)
  rw [Fintype.sum_prod_type]
  by_cases h : i.2=j.2
  · rw [if_pos h,Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    simp [h, mul_ite, ite_mul, eq_comm]
  · simp only [h,if_false]
    symm
    apply Finset.sum_eq_zero
    intro k _
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : i.2=t
    · have ht' : t≠j.2 := fun H => h (ht.trans H)
      simp [ht,ht']
    · simp [ht]

theorem spinMatrix_unitary {n : ℕ} (W : Matrix (Fin (n+1)) (Fin (n+1)) ℂ)
    (hW : W.conjTranspose * W = 1) :
    (spinMatrix W).conjTranspose * spinMatrix W = 1 := by
  rw [spinMatrix_conjTranspose,← spinMatrix_mul,hW,spinMatrix_one]

#print axioms spinMatrix_mul
#print axioms spinMatrix_unitary
end
end LLLCharge
