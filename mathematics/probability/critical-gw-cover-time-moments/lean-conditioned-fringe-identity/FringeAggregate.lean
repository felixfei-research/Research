import FringeNormalization

open scoped BigOperators ENNReal
namespace GWFringe

theorem weighted_sum {I J : Type*} [Fintype I] [Fintype J] (p : ℕ → ℝ≥0∞)
    (F : J → (I → ℕ) → ℝ≥0∞) :
    weighted p (fun x => ∑ j, F j x) = ∑ j, weighted p (F j) := by
  unfold weighted
  simp_rw [Finset.mul_sum]
  simp only [← tsum_fintype (L := SummationFilter.unconditional _)]
  rw [ENNReal.tsum_comm]

theorem conditionedFringe_sum {n : ℕ} {J : Type*} [Fintype J]
    (p : ℕ → ℝ≥0∞) (F : J → (Fin (n+1) → ℕ) → ℝ≥0∞) :
    conditionedFringeExpectation p (fun x => ∑ j, F j x) =
      ∑ j, conditionedFringeExpectation p (F j) := by
  classical
  simp only [conditionedFringeExpectation_eq, div_eq_mul_inv]
  have E (x : Fin (n+1) → ℕ) :
      restrictWord Total (fun x => ∑ j, F j x) x =
        ∑ j, restrictWord Total (F j) x := by
    by_cases hx : Total x <;> simp [restrictWord, hx]
  simp_rw [show restrictWord Total (fun x => ∑ j, F j x) =
    (fun x => ∑ j, restrictWord Total (F j) x) from funext E]
  rw [weighted_sum, Finset.mul_sum, Finset.sum_mul]

noncomputable def headRewardAt {n : ℕ} (m : Fin (n+1))
    (f : (Fin (m.val+1) → ℕ) → ℝ≥0∞) (x : Fin (n+1) → ℕ) : ℝ≥0∞ :=
  restrictWord (fun y => Total y ∧ GoodWord y) f
    (fun i => x (Fin.castLE (by have := m.isLt; omega) i))

noncomputable def balancedMass (p : ℕ → ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  weighted p (restrictWord (fun y : Fin k → ℕ => (∑ i, y i) = k) (fun _ => 1))

theorem conditionedFringe_at {n : ℕ} (m : Fin (n+1)) (p : ℕ → ℝ≥0∞)
    (f : (Fin (m.val+1) → ℕ) → ℝ≥0∞) :
    conditionedFringeExpectation p (headRewardAt m f) =
      (n+1 : ℝ≥0∞) *
        (weighted p (restrictWord (fun y => Total y ∧ GoodWord y) f) *
          balancedMass p (n-m.val)) / totalMass (n := n) p := by
  have hm : m.val ≤ n := Nat.le_of_lt_succ m.isLt
  obtain ⟨m,hm'⟩ := m
  dsimp only at hm ⊢
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show m+k-m=k by omega]
  have E : headRewardAt ⟨m,hm'⟩ f = headReward (k := k) f := by
    funext x
    rfl
  rw [E]
  simpa [balancedMass, balanced_iff] using conditioned_size_fringe_identity (m := m) (k := k) p f

/-- Expected sum of a family of nonnegative fringe rewards under size
conditioning. The index m here is one less than the fringe size. -/
theorem conditioned_fringe_sum_identity {n : ℕ} (p : ℕ → ℝ≥0∞)
    (f : (m : Fin (n+1)) → (Fin (m.val+1) → ℕ) → ℝ≥0∞) :
    conditionedFringeExpectation p (fun x => ∑ m, headRewardAt m (f m) x) =
      (n+1 : ℝ≥0∞) *
        (∑ m : Fin (n+1),
          weighted p (restrictWord (fun y => Total y ∧ GoodWord y) (f m)) *
          balancedMass p (n-m.val)) / totalMass (n := n) p := by
  rw [conditionedFringe_sum]
  simp_rw [conditionedFringe_at, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]

#print axioms conditioned_fringe_sum_identity
end GWFringe
