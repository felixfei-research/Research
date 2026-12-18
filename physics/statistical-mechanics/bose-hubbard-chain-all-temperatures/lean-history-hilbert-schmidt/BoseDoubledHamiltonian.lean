import BoseHistoryFactors

open scoped BigOperators Matrix Kronecker
noncomputable section
namespace BoseTransfer
set_option maxHeartbeats 1000000

def doubledCoupling (Q₁ Q₂ : ℕ) : Matrix (PairConfig Q₁ Q₂) (PairConfig Q₁ Q₂) ℝ :=
  pairedLadder Q₁ Q₂ true + pairedLadder Q₁ Q₂ false

def doubledH (Q₁ Q₂ : ℕ) (U μ J : ℝ) : Matrix (PairConfig Q₁ Q₂) (PairConfig Q₁ Q₂) ℝ :=
  Matrix.diagonal (fun p => site U μ p.1.val+site U μ p.2.val) - (2*J) • doubledCoupling Q₁ Q₂

theorem ladder_transpose (Q₁ Q₂ : ℕ) :
    (pairedLadder Q₁ Q₂ true)ᵀ = pairedLadder Q₁ Q₂ false := rfl

theorem doubled_isHermitian (Q₁ Q₂ : ℕ) (U μ J : ℝ) : (doubledH Q₁ Q₂ U μ J).IsHermitian := by
  unfold Matrix.IsHermitian
  change (doubledH Q₁ Q₂ U μ J).conjTranspose = _
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  have h : (pairedLadder Q₁ Q₂ false)ᵀ = pairedLadder Q₁ Q₂ true := by
    rw [← ladder_transpose, Matrix.transpose_transpose]
  simp only [doubledH,doubledCoupling,Matrix.transpose_add,Matrix.transpose_sub,
    Matrix.transpose_smul,Matrix.diagonal_transpose,ladder_transpose,h]
  rw [add_comm (pairedLadder _ _ false) (pairedLadder _ _ true)]

theorem paired_entry (Q₁ Q₂ : ℕ) (i j : PairConfig Q₁ Q₂) :
    pairedLadder Q₁ Q₂ true i j =
      if i.1.val=j.1.val+1 ∧ i.2.val=j.2.val+1 then
        Real.sqrt ((i.1.val:ℝ)*i.2.val) else 0 := by
  unfold pairedLadder
  by_cases h₁ : i.1.val=j.1.val+1 <;> by_cases h₂ : i.2.val=j.2.val+1 <;>
    simp [create,h₁,h₂]
  exact (Real.sqrt_mul (by positivity) _).symm

theorem paired_raise_sparse (Q₁ Q₂ : ℕ) :
    pairedLadder Q₁ Q₂ true =
      ∑ p : Fin Q₁ × Fin Q₂, Matrix.single (plusShift p) (minusShift p)
        (ladderWeight p.1.val p.2.val) := by
  ext i j
  simp only [Matrix.sum_apply,paired_entry]
  by_cases h : i.1.val=j.1.val+1 ∧ i.2.val=j.2.val+1
  · have h₁ : j.1.val < Q₁ := by have h' := i.1.isLt; omega
    have h₂ : j.2.val < Q₂ := by have h' := i.2.isLt; omega
    let p : Fin Q₁ × Fin Q₂ := (⟨j.1.val,h₁⟩,⟨j.2.val,h₂⟩)
    have hi : plusShift p = i := Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm)
    have hj : minusShift p = j := Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    rw [if_pos h]
    rw [Finset.sum_eq_single p]
    · simp [Matrix.single,hi,hj,ladderWeight,p,h.1,h.2]
    · intro q _ hq
      have hne : minusShift q ≠ j := fun he => hq (minusShift_inj (he.trans hj.symm))
      simp [Matrix.single,hne]
    · simp
  · rw [if_neg h,Finset.sum_eq_zero]
    intro p _
    by_cases hi : plusShift p = i <;> by_cases hj : minusShift p = j
    · exfalso
      apply h
      subst i; subst j
      exact ⟨rfl,rfl⟩
    · simp [Matrix.single, hj]
    · simp [Matrix.single, hi]
    · simp [Matrix.single, hi]

theorem pairing_matrix_form {Q₁ Q₂ : ℕ} (U μ J : ℝ) (v : PairConfig Q₁ Q₂ → ℝ) :
    v ⬝ᵥ (doubledH Q₁ Q₂ U μ J *ᵥ v) = pairedForm U μ J v := by
  have hs (i j : PairConfig Q₁ Q₂) (w : ℝ) :
      v ⬝ᵥ (Matrix.single i j w *ᵥ v) = w*v i*v j := by
    rw [Matrix.single_mulVec,dotProduct,Finset.sum_eq_single i]
    · simp; ring
    · intro z _ hz
      simp [Function.update_of_ne hz]
    · simp
  have ht : v ⬝ᵥ ((pairedLadder Q₁ Q₂ false) *ᵥ v) =
      v ⬝ᵥ ((pairedLadder Q₁ Q₂ true) *ᵥ v) := by
    rw [← ladder_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    exact dotProduct_comm _ _
  have h₁ : v ⬝ᵥ ((pairedLadder Q₁ Q₂ true) *ᵥ v) =
      ∑ p : Fin Q₁ × Fin Q₂, ladderWeight p.1.val p.2.val * v (plusShift p) * v (minusShift p) := by
    rw [paired_raise_sparse, Matrix.sum_mulVec, dotProduct_sum]
    simp_rw [hs]
  unfold doubledH doubledCoupling pairedForm diagonalEnergy pairQuadratic
  rw [Matrix.sub_mulVec, dotProduct_sub,Matrix.smul_mulVec,dotProduct_smul,Matrix.add_mulVec,
    dotProduct_add, ht, h₁]
  simp only [Matrix.mulVec_diagonal, dotProduct,Pi.smul_apply,smul_eq_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro p _
    ring
  · rw [←Finset.sum_add_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring

end BoseTransfer
