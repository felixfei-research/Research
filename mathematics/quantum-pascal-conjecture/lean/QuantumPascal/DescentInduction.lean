import Lean

/-!
The abstract induction scheme used by the rectangle proof.

`P u v` is intended to quantify over *all* valid starting rectangles and
segment lengths with step sizes `(u, v)`. The four mathematical inputs are
explicit hypotheses, not declarations of new axioms. This file does not
instantiate them with quantum binomials or claim the full conjecture.
-/

namespace QuantumPascal

theorem descent_induction
    (P : Nat → Nat → Prop)
    (base_zero : ∀ v, P 0 v)
    (base_equal : ∀ u, P u u)
    (swap : ∀ u v, P u v → P v u)
    (reduce : ∀ u v, 0 < u → u < v → P (v - u) u → P u v) :
    ∀ u v, P u v := by
  have aux : ∀ n u v, n = u + v → P u v := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro u v hn
      have upper : ∀ a b, a + b = n → a ≤ b → P a b := by
        intro a b hab hab_le
        by_cases ha : a = 0
        · subst a
          exact base_zero b
        by_cases he : a = b
        · subst b
          exact base_equal a
        have hp : 0 < a := by omega
        have hlt : a < b := by omega
        have hs : (b - a) + a < n := by omega
        exact reduce a b hp hlt (ih ((b - a) + a) hs (b - a) a rfl)
      by_cases huv : u ≤ v
      · exact upper u v hn.symm huv
      · exact swap v u (upper v u (by omega) (by omega))
  intro u v
  exact aux (u + v) u v rfl

#print axioms descent_induction

end QuantumPascal
