import FringeBlocks

open scoped BigOperators ENNReal
namespace GWFringe

theorem iid_weight_one {n : ℕ} (p : ℕ → ℝ≥0∞) (hp : ∑' j, p j = 1) :
    weighted p (fun (_ : Fin n → ℕ) => 1) = 1 := by
  induction n with
  | zero =>
    letI : Unique (Fin 0 → ℕ) :=
      ⟨⟨fun i => Fin.elim0 i⟩, fun x => funext fun i => Fin.elim0 i⟩
    unfold weighted wordWeight
    simp
  | succ n ih =>
    have h1 : weighted p (fun (_ : Fin 1 → ℕ) => 1) = 1 := by
      let E : ℕ ≃ (Fin 1 → ℕ) :=
        { toFun := fun k _ => k
          invFun := fun x => x 0
          left_inv := fun _ => rfl
          right_inv := by intro x; funext i; exact congrArg x (Subsingleton.elim _ _) }
      unfold weighted
      rw [← E.tsum_eq]
      simpa [wordWeight, Fin.prod_univ_one, E] using hp
    simpa using (weighted_fin_split (m := n) (k := 1) p (fun _ => 1) (fun _ => 1)).trans
      (by rw [ih, h1, mul_one])

theorem treeMass_le_one {n : ℕ} (p : ℕ → ℝ≥0∞) (hp : ∑' j, p j = 1) :
    treeMass (n := n) p ≤ 1 := by
  classical
  rw [← iid_weight_one (n := n+1) p hp]
  unfold treeMass weighted
  apply ENNReal.tsum_le_tsum
  intro x
  unfold restrictWord
  split <;> simp

theorem conditioned_tree_normalized {n : ℕ} (p : ℕ → ℝ≥0∞)
    (hp : ∑' j, p j = 1) (hpos : totalMass (n := n) p ≠ 0) :
    (∑' x : Fin (n+1) → ℕ,
       wordWeight p x * restrictWord (fun y => Total y ∧ GoodWord y) (fun _ => 1) x /
         treeMass (n := n) p) = 1 := by
  have hn : treeMass (n := n) p ≠ 0 := by
    intro hz
    apply hpos
    rw [← treeMass_mul_size, hz, mul_zero]
  have ht : treeMass (n := n) p ≠ ∞ := ne_top_of_le_ne_top (by simp) (treeMass_le_one p hp)
  simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  change treeMass (n := n) p * (treeMass (n := n) p)⁻¹ = 1
  exact ENNReal.mul_inv_cancel hn ht

#print axioms iid_weight_one
#print axioms conditioned_tree_normalized
end GWFringe

namespace GWFringe
open scoped BigOperators ENNReal

theorem incrementSum_eq {n : ℕ} (x : Fin n → ℕ) :
    incrementSum x = (∑ i, x i : ℕ) - (n : ℤ) := by
  unfold incrementSum
  rw [Finset.sum_sub_distrib]
  simp [Nat.cast_sum]

theorem balanced_iff {n : ℕ} (x : Fin n → ℕ) :
    incrementSum x = 0 ↔ (∑ i, x i) = n := by
  rw [incrementSum_eq]
  omega

theorem total_iff {n : ℕ} (x : Fin (n+1) → ℕ) :
    Total x ↔ (∑ i, x i) = n := by
  unfold Total
  rw [prefixQueue_total, incrementSum_eq]
  simp only [Nat.cast_add, Nat.cast_one]
  omega

/-- Literal P(Sₙ₊₁ = n) under the iid offspring weights. -/
theorem totalMass_eq_pointMass {n : ℕ} (p : ℕ → ℝ≥0∞) :
    totalMass (n := n) p =
      weighted p (restrictWord (fun x : Fin (n+1) → ℕ => (∑ i, x i) = n) (fun _ => 1)) := by
  unfold totalMass
  simp_rw [show @Total n = fun x => (∑ i, x i) = n from funext fun x => propext (total_iff x)]

end GWFringe
