import FringeWeights

open scoped BigOperators ENNReal
namespace GWFringe

section
variable {I J : Type*} [Fintype I] [Fintype J]

def splitSumWord (a : I → ℕ) (b : J → ℕ) : I ⊕ J → ℕ := Sum.elim a b

def sumWordEquiv : (I ⊕ J → ℕ) ≃ (I → ℕ) × (J → ℕ) :=
  { toFun := fun x => (x ∘ Sum.inl, x ∘ Sum.inr)
    invFun := fun x => splitSumWord x.1 x.2
    left_inv := by
      intro x
      funext i
      cases i <;> rfl
    right_inv := by intro x; rfl }

theorem wordWeight_split (p : ℕ → ℝ≥0∞) (a : I → ℕ) (b : J → ℕ) :
    wordWeight p (splitSumWord a b) = wordWeight p a * wordWeight p b := by
  rw [wordWeight, Fintype.prod_sum_type]
  rfl

/-- Exact factorization of two disjoint blocks under the countable product
law, without presupposing a conditional independence statement. -/
theorem weighted_tsum_split (p : ℕ → ℝ≥0∞)
    (A : (I → ℕ) → ℝ≥0∞) (B : (J → ℕ) → ℝ≥0∞) :
    (∑' x : I ⊕ J → ℕ, wordWeight p x * (A (x ∘ Sum.inl) * B (x ∘ Sum.inr))) =
    (∑' a, wordWeight p a * A a) * (∑' b, wordWeight p b * B b) := by
  rw [← sumWordEquiv.symm.tsum_eq
    (fun x : I ⊕ J → ℕ => wordWeight p x * (A (x ∘ Sum.inl) * B (x ∘ Sum.inr)))]
  rw [ENNReal.tsum_prod']
  change (∑' a : I → ℕ, ∑' b : J → ℕ, wordWeight p (splitSumWord a b) * (A a * B b)) = _
  simp only [wordWeight_split]
  simp_rw [mul_mul_mul_comm, ENNReal.tsum_mul_left]
  exact ENNReal.tsum_mul_right

end

#print axioms weighted_tsum_split
end GWFringe
