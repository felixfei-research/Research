import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-!
# Flattening the finite rooted doubling recurrence

A generation with m prior labels contributes one factor and leaves
2m prior labels for the next generation. The root is kept separate.
This is a reusable recurrence identity, not an assertion about an
unread historical declaration.
-/

open scoped BigOperators

namespace CriticalRange
noncomputable section

def hlyRootedDoublingFactor {A : Type*} [Monoid A] (f : ℕ → ℕ → A) : ℕ → ℕ → ℕ → A
  | 0, _, _ => 1
  | q+1, k, m => f k m * hlyRootedDoublingFactor f q (k+1) (2*m)

theorem hly_rooted_doubling_factor_flat {A : Type*} [CommMonoid A]
    (f : ℕ → ℕ → A) (q k m : ℕ) :
    hlyRootedDoublingFactor f q k m =
      ∏ i ∈ Finset.range q, f (k+i) (m*(2 : ℕ)^i) := by
  induction q generalizing k m with
  | zero => simp [hlyRootedDoublingFactor]
  | succ q ih =>
    rw [hlyRootedDoublingFactor,ih,Finset.prod_range_succ']
    simp only [Nat.add_zero,pow_zero,mul_one]
    rw [mul_comm (f k m)]
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [show k+1+i = k+(i+1) by omega,pow_succ]
    congr 1
    ac_rfl

theorem hly_rooted_doubling_tail_count (p : ℕ) :
    1 + (∑ j ∈ Finset.range p, (2 : ℕ)^j) = 2^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ,pow_succ]
    omega

theorem hly_rooted_doubling_width_one {A : Type*} [Monoid A] (w : ℕ → A) :
    hlyRootedDoublingFactor (fun k m => w k ^ m) 1 0 1 = w 0 := by
  simp [hlyRootedDoublingFactor]

theorem hly_rooted_doubling_width_two {A : Type*} [Monoid A] (w : ℕ → A) :
    hlyRootedDoublingFactor (fun k m => w k ^ m) 2 0 1 = w 0 * w 1^2 := by
  norm_num [hlyRootedDoublingFactor]

theorem hly_rooted_doubling_radial_two (C : ℕ → ℝ) :
    hlyRootedDoublingFactor (fun k m => (m.factorial : ℝ) * C k ^ m) 2 0 1 =
      C 0 * (2*C 1^2) := by
  norm_num [hlyRootedDoublingFactor,Nat.factorial]

end
end CriticalRange
