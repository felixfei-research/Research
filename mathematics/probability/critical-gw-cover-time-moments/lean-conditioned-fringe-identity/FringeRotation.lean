import FringeDescent
import FringeProduct
import Mathlib.Algebra.Group.Fin.Basic

open scoped BigOperators ENNReal
namespace GWFringe

def finWord {n : ℕ} (x : Fin (n+1) → ℕ) (k : ℕ) : ℕ :=
  x (Fin.ofNat (n+1) k)

def rotate {n : ℕ} (x : Fin (n+1) → ℕ) (s : Fin (n+1)) : Fin (n+1) → ℕ :=
  x ∘ Equiv.addLeft s

theorem rotate_comp {n : ℕ} (x : Fin (n+1) → ℕ) (s t : Fin (n+1)) :
    rotate (rotate x s) t = rotate x (s+t) := by
  funext i
  change x (s+(t+i)) = x (s+t+i)
  rw [add_assoc]

theorem rotate_zero {n : ℕ} (x : Fin (n+1) → ℕ) : rotate x 0 = x := by
  funext i
  change x (0+i) = x i
  rw [zero_add]

theorem finWord_rotate {n : ℕ} (x : Fin (n+1) → ℕ) (s : Fin (n+1)) (k : ℕ) :
    finWord (rotate x s) k = finWord x (s.val+k) := by
  apply congrArg x
  apply Fin.ext
  change (s.val + k % (n+1)) % (n+1) = (s.val+k) % (n+1)
  rw [Nat.add_mod_mod]

end GWFringe

namespace GWFringe

theorem finWord_sub_period {n : ℕ} (x : Fin (n+1) → ℕ) {k : ℕ} (hk : n+1 ≤ k) :
    finWord x (k-(n+1)) = finWord x k := by
  apply congrArg x
  apply Fin.ext
  change (k-(n+1))%(n+1) = k%(n+1)
  conv_rhs => rw [show k=k-(n+1)+(n+1) by omega, Nat.add_mod_right]

theorem prefix_rotate {n : ℕ} (x : Fin (n+1) → ℕ) (s : Fin (n+1)) (k : ℕ) :
    prefixQueue (finWord (rotate x s)) k = circularPartial (finWord x) (n+1) s.val k := by
  induction k with
  | zero =>
    simp [circularPartial, s.isLt, prefixQueue_zero]
  | succ k ih =>
    rw [prefixQueue_succ, ih, finWord_rotate]
    unfold circularPartial
    by_cases h : s.val+k < n+1
    · rw [if_pos h]
      split
      · rw [show s.val+(k+1)=s.val+k+1 by omega, prefixQueue_succ]
        ring
      · have H : s.val+k+1=n+1 := by omega
        rw [show s.val+(k+1)-(n+1)=0 by omega, prefixQueue_zero]
        have E := prefixQueue_succ (finWord x) (s.val+k)
        rw [H] at E
        rw [E]
        ring
    · rw [if_neg h, if_neg (by omega)]
      have E := prefixQueue_succ (finWord x) (s.val+k-(n+1))
      rw [finWord_sub_period x (k := s.val+k) (by omega)] at E
      rw [show s.val+(k+1)-(n+1)=(s.val+k-(n+1))+1 by omega, E]
      ring

def Total {n : ℕ} (x : Fin (n+1) → ℕ) : Prop := prefixQueue (finWord x) (n+1) = -1

def GoodWord {n : ℕ} (x : Fin (n+1) → ℕ) : Prop :=
  ∀ k < n+1, 0 ≤ prefixQueue (finWord x) k

theorem total_rotate {n : ℕ} (x : Fin (n+1) → ℕ) (s : Fin (n+1)) :
    Total (rotate x s) ↔ Total x := by
  unfold Total
  rw [prefix_rotate]
  have H : circularPartial (finWord x) (n+1) s.val (n+1) =
      prefixQueue (finWord x) (n+1) := by
    unfold circularPartial
    rw [if_neg (by omega), Nat.add_sub_cancel]
    ring
  rw [H]

theorem unique_good_rotation {n : ℕ} {x : Fin (n+1) → ℕ} (hx : Total x) :
    ∃! s : Fin (n+1), GoodWord (rotate x s) := by
  obtain ⟨m, ⟨hm, hg⟩, hu⟩ := queue_cycle_lemma (n := n+1) (x := finWord x)
    (by omega) hx
  refine ⟨⟨m,hm⟩, ?_, ?_⟩
  · intro k hk
    rw [prefix_rotate]
    exact hg k hk
  · intro s hs
    apply Fin.ext
    exact hu s.val ⟨s.isLt, by simpa only [GoodWord, prefix_rotate] using hs⟩

#print axioms unique_good_rotation
end GWFringe
