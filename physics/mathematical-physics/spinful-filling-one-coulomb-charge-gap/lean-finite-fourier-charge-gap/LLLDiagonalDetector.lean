import LLLPauliOccupation
open scoped BigOperators
namespace LLLCharge
noncomputable section

def occupationWeight {m : ℕ} (r : ℝ) (J : ℕ) (j : Fin (m+1)) : ℝ :=
  if j.val<J then r^j.val else 0

def weightedDiagonal (m : ℕ) (r : ℝ) (J : ℕ) : Matrix (Fin (m+1)) (Fin (m+1)) ℂ :=
  Matrix.diagonal (fun j => (occupationWeight r J j : ℂ))

def centeredSpinDetector {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (B : Matrix (Fin (m+1)) (Fin (m+1)) ℂ) (ψ : (I → spinOrb m) → ℂ) (x : I → spinOrb m) :=
  dGamma (spinMatrix B) ψ x - B.trace * ψ x

theorem weightedDiagonal_spin {m : ℕ} (r : ℝ) (J : ℕ) :
    spinMatrix (weightedDiagonal m r J) =
      Matrix.diagonal (fun j : spinOrb m => (occupationWeight r J j.1 : ℂ)) := by
  ext i j
  have hpair : i=j ↔ i.1=j.1 ∧ i.2=j.2 :=
    ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩,fun h => Prod.ext h.1 h.2⟩
  by_cases h₁ : i.1=j.1 <;> by_cases h₂ : i.2=j.2 <;>
    simp [weightedDiagonal,spinMatrix,Matrix.diagonal_apply,h₁,h₂,hpair]

theorem occupation_weighted_sum {m : ℕ} {I : Type*} [Fintype I]
    (x : I → spinOrb m) (w : Fin (m+1) → ℝ) :
    (∑ i, w (x i).1) = ∑ j, w j * occupation x j := by
  classical
  have H := Finset.sum_fiberwise (s := (Finset.univ : Finset I))
    (fun i => (x i).1) (fun i => w (x i).1)
  rw [← H]
  apply Finset.sum_congr rfl
  intro j _
  have E (i : I) (hi : i ∈ Finset.univ.filter (fun i => (x i).1=j)) :
      w (x i).1 = w j := congrArg w (Finset.mem_filter.mp hi).2
  rw [Finset.sum_congr rfl E]
  simp [occupation, mul_comm]

theorem centeredSpinDetector_diagonal {m : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
    (r : ℝ) (J : ℕ) (ψ : (I → spinOrb m) → ℂ) (x : I → spinOrb m) :
    centeredSpinDetector (weightedDiagonal m r J) ψ x =
      ((∑ j ∈ Finset.range (m+1), r^j * PauliDigit x J j : ℝ) : ℂ) * ψ x := by
  unfold centeredSpinDetector
  rw [weightedDiagonal_spin,dGamma_diagonal,weightedDiagonal,Matrix.trace_diagonal,← sub_mul]
  congr 1
  rw [← Complex.ofReal_sum,← Complex.ofReal_sum,← Complex.ofReal_sub]
  congr 1
  rw [occupation_weighted_sum,← Finset.sum_sub_distrib,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  have hj' := j.isLt
  simp only [PauliDigit, hj', dif_pos]
  by_cases hJ : j<J <;> simp [occupationWeight,hJ,mul_sub]

theorem weightedDiagonal_sq {m : ℕ} (r : ℝ) (J : ℕ) :
    weightedDiagonal m r J * weightedDiagonal m r J = weightedDiagonal m (r^2) J := by
  unfold weightedDiagonal
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext j
  by_cases h : j.val<J <;> simp [occupationWeight,h,pow_mul,pow_two, mul_pow]

#print axioms centeredSpinDetector_diagonal
#print axioms weightedDiagonal_sq
end
end LLLCharge
