import FringeStacks

open scoped BigOperators ENNReal
namespace GWFringe

def initialBlock {n : ℕ} (m : Fin (n+1)) (x : Fin (n+1) → ℕ) : Fin (m.val+1) → ℕ :=
  fun i => x (Fin.castLE (by have := m.isLt; omega) i)

theorem initialBlock_firstDescent {n : ℕ} (m : Fin (n+1)) (x : Fin (n+1) → ℕ) :
    (Total (initialBlock m x) ∧ GoodWord (initialBlock m x)) ↔
      FirstBlock (finWord x) 0 (m.val+1) := by
  have hm : m.val ≤ n := Nat.le_of_lt_succ m.isLt
  obtain ⟨m,hm'⟩ := m
  dsimp only at hm ⊢
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact left_firstBlock_iff (m := m) (k := k) x

theorem headRewardAt_firstDescent {n : ℕ} (m : Fin (n+1)) (x : Fin (n+1) → ℕ)
    (f : (Fin (m.val+1) → ℕ) → ℝ≥0∞) :
    headRewardAt m f x =
      restrictWord (fun (z : Fin (n+1) → ℕ) => FirstBlock (finWord z) 0 (m.val+1))
        (fun z => f (initialBlock m z)) x := by
  classical
  have H := initialBlock_firstDescent m x
  unfold headRewardAt restrictWord
  by_cases h : FirstBlock (finWord x) 0 (m.val+1)
  · have h' := H.mpr h
    unfold initialBlock at h'
    rw [if_pos h', if_pos h]
    rfl
  · have h' := mt H.mp h
    unfold initialBlock at h'
    rw [if_neg h', if_neg h]

/-- The printed conditioned-fringe expectation formula, with the plane
tree encoded by its preorder queue, and the denominator written as the
literal offspring-sum point mass. -/
theorem actual_conditioned_gw_fringe_identity {n : ℕ} (p : ℕ → ℝ≥0∞)
    (hp : ∑' j, p j = 1) (hpos : totalMass (n := n) p ≠ 0)
    (f : (m : Fin (n+1)) → (Fin (m.val+1) → ℕ) → ℝ≥0∞) :
    (∑' x : Fin (n+1) → ℕ,
      wordWeight p x * restrictWord (fun y => Total y ∧ GoodWord y) (fun _ => 1) x /
        treeMass (n := n) p) = 1 ∧
    conditionedFringeExpectation p
      (fun x => ∑ m,
        restrictWord (fun (z : Fin (n+1) → ℕ) => FirstBlock (finWord z) 0 (m.val+1))
          (fun z => f m (initialBlock m z)) x) =
      (n+1 : ℝ≥0∞) *
        (∑ m : Fin (n+1),
          weighted p (restrictWord (fun y => Total y ∧ GoodWord y) (f m)) *
            balancedMass p (n-m.val)) /
        weighted p (restrictWord (fun x : Fin (n+1) → ℕ => (∑ i, x i) = n) (fun _ => 1)) := by
  refine ⟨conditioned_tree_normalized p hp hpos, ?_⟩
  simp_rw [← headRewardAt_firstDescent]
  rw [conditioned_fringe_sum_identity, totalMass_eq_pointMass]

#check actual_conditioned_gw_fringe_identity
#print axioms actual_conditioned_gw_fringe_identity
end GWFringe

namespace GWFringe

/-- The finite queue codes used for the conditioned law are exactly the
degree inputs for which the standard preorder slot process first stops at
size n+1. No finite-tree normalization is assumed. -/
theorem finite_preorder_stops_iff {n : ℕ} (x : Fin (n+1) → ℕ) :
    (Total x ∧ GoodWord x) ↔
      (depthRun (finWord x) 0 (n+1) [none] = [] ∧
        ∀ j<n+1, depthRun (finWord x) 0 j [none] ≠ []) := by
  have HE : (Total x ∧ GoodWord x) ↔ FirstBlock (finWord x) 0 (n+1) := by
    simp [Total, GoodWord, FirstBlock, prefixQueue_zero]
  rw [HE]
  constructor
  · exact firstBlock_stack_empty
  · rintro ⟨hend,hactive⟩
    have Pos (j : ℕ) (hj : j<n+1) :
        0 < (1 : ℤ) + prefixQueue (finWord x) j := by
      induction j using Nat.strong_induction_on with
      | h j ih =>
        have H := depthRun_length (x := finWord x) (s := 0) (m := j) (slots := [none])
          (fun i hi => by simpa [prefixQueue_zero] using ih i hi (lt_trans hi hj))
        have hl : 0 < (depthRun (finWord x) 0 j [none]).length :=
          List.length_pos_iff.mpr (hactive j hj)
        simp [prefixQueue_zero] at H
        omega
    have H := depthRun_length (x := finWord x) (s := 0) (m := n+1) (slots := [none])
      (fun j hj => by simpa [prefixQueue_zero] using Pos j hj)
    simp [hend, prefixQueue_zero] at H
    simp only [FirstBlock, Nat.zero_lt_succ, zero_add, prefixQueue_zero, zero_sub, true_and]
    exact ⟨by omega, fun j hj => by have := Pos j hj; omega⟩

#print axioms finite_preorder_stops_iff
end GWFringe
