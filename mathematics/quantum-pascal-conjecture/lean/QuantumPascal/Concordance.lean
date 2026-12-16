import QuantumPascal.Diagonal
import QuantumPascal.SingleEntry
import QuantumPascal.OrderEquivalence

namespace QuantumPascal

/-- A comparison on the original diagonal, with the nonnegative gap and only
valid triangle entries, using rational positivity in the [m] basis. -/
def PaperConjectureTwo : Prop :=
  ∀ n k α β i gap : ℤ, 0 ≤ k → k ≤ n → -1 ≤ α → 0 ≤ β → 1 ≤ i → 0 ≤ gap →
    (∀ t : ℤ, 0 ≤ t → t ≤ i+gap+1 → 0 ≤ k+β*t ∧ k+β*t ≤ n-α*t) →
    let f := diagonal qbinom n k α β
    RationalCharacterPositive (f (i+gap) * f i - f (i+gap+1) * f (i-1))

private theorem valid_prefix (n k α β T : ℤ) (hk : 0 ≤ k) (hn : k ≤ n) (hβ : 0 ≤ β)
    (hend : k+β*T ≤ n-α*T) (t : ℤ) (ht : 0 ≤ t) (htT : t ≤ T) :
    0 ≤ k+β*t ∧ k+β*t ≤ n-α*t := by
  refine ⟨add_nonneg hk (mul_nonneg hβ ht), ?_⟩
  by_cases h : 0 ≤ α+β
  · linarith only [mul_le_mul_of_nonneg_left htT h, hend]
  · linarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) ht, hn]

/-- Changing the index convention, reordering commutative factors, extending
the diagonal by zeros and changing the coefficient ring for positivity
preserve the conjecture. This equivalence is independent of the descent. -/
theorem original_iff_paper :
    GKStatement qbinom Positive ↔ PaperConjectureTwo := by
  rw [zero_extension_iff qbinom Positive qbinom_invalid qbinom_positive @positive_mul]
  constructor
  · intro h n k α β i g hk hn hα hβ hi hg valid
    have hs := h n k α β i (i+g) hk hn hα hβ hi (by omega)
      (valid (i-1) (by omega) (by omega)).2 (valid (i+g+1) (by omega) le_rfl).2
    apply (positive_iff_rationalCharacterPositive _).1
    dsimp only at hs ⊢
    rwa [mul_comm (diagonal qbinom n k α β (i+g)), mul_comm (diagonal qbinom n k α β (i+g+1))]
  · intro h n k α β i j hk hn hα hβ hi hj _ hend
    have hs := h n k α β i (j-i) hk hn hα hβ hi (by omega)
      (fun t ht htT => valid_prefix n k α β (j+1) hk hn hβ hend t ht (by omega))
    rw [show i+(j-i) = j by omega] at hs
    dsimp only at hs ⊢
    apply (positive_iff_rationalCharacterPositive _).2
    rwa [mul_comm (diagonal qbinom n k α β i), mul_comm (diagonal qbinom n k α β (i-1))]

end QuantumPascal
