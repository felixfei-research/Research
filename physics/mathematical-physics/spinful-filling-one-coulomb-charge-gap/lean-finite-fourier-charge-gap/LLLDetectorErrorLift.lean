import LLLComparatorSpectrum
open scoped BigOperators
namespace LLLCharge
noncomputable section

def slotReplaceEquiv {I O : Type*} [DecidableEq I] (i : I) :
    ((I → O) × O) ≃ ((I → O) × O) :=
  Function.Involutive.toPerm (f := fun z : (I → O) × O => (Function.update z.1 i z.2,z.1 i)) (by
      intro z
      apply Prod.ext
      · funext j
        by_cases h : j=i
        · subst j; simp
        · simp [Function.update_of_ne h]
      · simp)

theorem replacement_sum_sq {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O] (i : I)
    (ψ : (I → O) → ℂ) :
    (∑ x : I → O, ∑ o : O, ‖ψ (Function.update x i o)‖^2) =
      (Fintype.card O:ℝ)*∑ x, ‖ψ x‖^2 := by
  rw [← Fintype.sum_prod_type (fun z : (I → O) × O => ‖ψ (Function.update z.1 i z.2)‖^2)]
  have H := Equiv.sum_comp (slotReplaceEquiv (O:=O) i) (fun z => ‖ψ z.1‖^2)
  change (∑ z : (I → O) × O, ‖ψ (Function.update z.1 i z.2)‖^2) = _
  change (∑ z : (I → O) × O, ‖ψ ((slotReplaceEquiv i) z).1‖^2) = _
  rw [H]
  rw [Fintype.sum_prod_type]
  simp [nsmul_eq_mul,← Finset.mul_sum]

set_option maxHeartbeats 1000000 in
theorem dGamma_max_entry_error {I O : Type*} [Fintype I] [DecidableEq I] [Fintype O]
    (A : Matrix O O ℂ) {ε : ℝ} (hε : 0≤ε) (hA : ∀ i j, ‖A i j‖≤ε)
    (ψ : (I → O) → ℂ) :
    (∑ x, ‖dGamma A ψ x‖^2) ≤
      (((Fintype.card I:ℝ)*(Fintype.card O:ℝ))*ε)^2 * (∑ x, ‖ψ x‖^2) := by
  let K := Fintype.card I * Fintype.card O
  let f := fun (x : I → O) (p : I × O) => ‖ψ (Function.update x p.1 p.2)‖
  have Hx (x : I → O) : ‖dGamma A ψ x‖ ≤ ε * ∑ p : I × O, f x p := by
    rw [dGamma,← Fintype.sum_prod_type (fun z : I × O => A (x z.1) z.2 * ψ (Function.update x z.1 z.2)),Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun p _ => ?_))
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA _ _) (norm_nonneg _)
  have H (x : I → O) : ‖dGamma A ψ x‖^2 ≤ ε^2 * (K:ℝ) * ∑ p, (f x p)^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (Hx x) _).trans ?_
    rw [mul_pow,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa [K] using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f x))
  refine (Finset.sum_le_sum (fun x _ => H x)).trans_eq ?_
  rw [← Finset.mul_sum,Finset.sum_comm]
  have HS : (∑ p : I × O, ∑ x, (f x p)^2) = (K:ℝ)* ∑ x, ‖ψ x‖^2 := by
    rw [Fintype.sum_prod_type]
    simp only [f]
    simp_rw [← Finset.sum_comm (s := (Finset.univ : Finset (I → O))) (t := (Finset.univ : Finset O)),
      replacement_sum_sq]
    simp [K,Nat.cast_mul,nsmul_eq_mul,mul_assoc]
  rw [HS]
  push_cast [K]
  ring

#print axioms dGamma_max_entry_error
end
end LLLCharge
