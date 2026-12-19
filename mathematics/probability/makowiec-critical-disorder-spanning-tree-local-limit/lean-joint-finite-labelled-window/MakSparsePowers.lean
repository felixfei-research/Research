import MakCountableStep
import Mathlib.Combinatorics.SimpleGraph.Walk
open Finset
namespace MakWindow
variable {V : Type*} [DecidableEq V]

theorem LocalStep.operator_apply (W : LocalStep V) (f : L2 V) (i : V) :
    W.operator f i = ∑ j ∈ W.row i, W.w i j * f j := rfl

/-- Same physical locally retained rows, including diagonal, give the same
polynomial window term independently of the whole vertex-set cardinality. -/
theorem local_sparse_power
    (G : SimpleGraph V) (W W' : LocalStep V)
    (hSupp : ∀ i j, i ≠ j → ¬G.Adj i j → W'.w i j = 0)
    (f : L2 V) (k : ℕ) (x : V)
    (heq : ∀ u, (∃ p : G.Walk x u, p.length ≤ k) → ∀ v, W.w u v = W'.w u v) :
    ((W.operator^k) f) x = ((W'.operator^k) f) x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change (W.operator ((W.operator^k) f)) x = (W'.operator ((W'.operator^k) f)) x
    rw [W.operator_apply, W'.operator_apply]
    let T := W.row x ∪ W'.row x
    rw [sum_subset (subset_union_left : W.row x ⊆ T) (fun j _ hj => by simp [W.support _ _ hj]),
      sum_subset (subset_union_right : W'.row x ⊆ T) (fun j _ hj => by simp [W'.support _ _ hj])]
    apply sum_congr rfl
    intro j _
    rw [heq x ⟨SimpleGraph.Walk.nil, by simp⟩ j]
    by_cases h : x=j ∨ G.Adj x j
    · congr 1
      apply ih j
      intro u hu v
      apply heq u _ v
      obtain ⟨p,hp⟩ := hu
      rcases h with h|h
      · subst j
        exact ⟨p, hp.trans (Nat.le_succ _)⟩
      · exact ⟨SimpleGraph.Walk.cons h p, by simpa [Nat.add_comm] using Nat.succ_le_succ hp⟩
    · simp only [not_or] at h
      simp [hSupp x j h.1 h.2]

end MakWindow
