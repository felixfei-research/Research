import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace FringePruning

/-- Distance along a segment of a unit-step walk is at most its length. -/
theorem step_walk_bound {V : Type*} (d : V → V → ℕ) (w : ℕ → V)
    (diag : ∀ x, d x x = 0) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (step : ∀ k, d (w k) (w (k+1)) ≤ 1)
    (i n : ℕ) : d (w i) (w (i+n)) ≤ n := by
  induction n with
  | zero => simp [diag]
  | succ n ih =>
    have t := tri (w i) (w (i+n)) (w (i+n+1))
    have e := step (i+n)
    change d (w i) (w (i+n+1)) ≤ n+1
    omega

/-- A concrete finite cover obtained by sampling the retained subtree's
walk. The two inputs about pruning are its radius-r attachment and a
walk of length 2L visiting the attached vertices, with L ≤ tall. -/
theorem sampled_fringe_cover {V : Type*} [DecidableEq V]
    (d : V → V → ℕ) (w : ℕ → V) (r L tall : ℕ) (hr : 0 < r) (hL : L ≤ tall)
    (diag : ∀ x, d x x = 0) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (step : ∀ k, d (w k) (w (k+1)) ≤ 1)
    (attach : ∀ v, ∃ j ≤ 2*L, d (w j) v ≤ r) :
    ∃ S : Finset V, (∀ v, ∃ c ∈ S, d c v ≤ 2*r) ∧ r*S.card ≤ r+2*tall := by
  let Q := Finset.range (2*L/r+1)
  let S := Q.image (fun k => w (k*r))
  refine ⟨S, ?_, ?_⟩
  · intro v
    obtain ⟨j,hj,hd⟩ := attach v
    let k := j/r
    have hk : k ∈ Q := by
      apply Finset.mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.div_le_div_right hj)
    have he : j % r + k*r = j := by
      simpa [k, Nat.mul_comm] using Nat.mod_add_div j r
    have hw := step_walk_bound d w diag tri step (k*r) (j%r)
    rw [show k*r+j%r=j by omega] at hw
    have hh := Nat.mod_lt j hr
    exact ⟨w (k*r), Finset.mem_image.mpr ⟨k,hk,rfl⟩,
      le_trans (tri (w (k*r)) (w j) v) (by omega)⟩
  · have hc : S.card ≤ 2*L/r+1 := by
      simpa [S,Q] using (Finset.card_image_le (s := Q) (f := fun k => w (k*r)))
    have ha := Nat.mul_le_mul_left r hc
    have hd := Nat.div_mul_le_self (2*L) r
    rw [Nat.mul_add, Nat.mul_one] at ha
    rw [Nat.mul_comm r (2*L/r)] at ha
    omega

/-- Reduce fringe attachment to the first deleted child and its fringe
height. The supplied walk enumerates the retained vertices; its length
bound is counted by the tall-fringe vertex set. -/
theorem cover_of_retained_walk {V : Type*} [DecidableEq V]
    (d : V → V → ℕ) (w : ℕ → V) (H : V → ℕ)
    (keep : V → Prop) (r L : ℕ) (tall : Finset V)
    (hr : 0 < r) (hL : L ≤ tall.card)
    (diag : ∀ x, d x x = 0) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (step : ∀ k, d (w k) (w (k+1)) ≤ 1)
    (visit : ∀ x, keep x → ∃ j ≤ 2*L, w j = x)
    (split : ∀ v, keep v ∨ ∃ p u, keep p ∧ d p u ≤ 1 ∧ H u < r ∧ d u v ≤ H u) :
    ∃ S : Finset V, (∀ v, ∃ c ∈ S, d c v ≤ 2*r) ∧ r*S.card ≤ r+2*tall.card := by
  apply sampled_fringe_cover d w r L tall.card hr hL diag tri step
  intro v
  rcases split v with hv | ⟨p,u,hp,hu,ht,hv⟩
  · obtain ⟨j,hj,he⟩ := visit v hv
    exact ⟨j,hj,by simp [he,diag]⟩
  · obtain ⟨j,hj,he⟩ := visit p hp
    refine ⟨j,hj,?_⟩
    rw [he]
    have ht' := tri p u v
    omega

/-- Minimum cardinality among finite closed-ball covers, defined when
there is a witness cover. -/
noncomputable def coverNumber {V : Type*} [DecidableEq V]
    (d : V → V → ℕ) (s : ℕ)
    (hex : ∃ n, ∃ S : Finset V, S.card = n ∧ ∀ v, ∃ c ∈ S, d c v ≤ s) : ℕ := by
  classical
  exact Nat.find hex

theorem coverNumber_bound {V : Type*} [DecidableEq V]
    (d : V → V → ℕ) (w : ℕ → V) (H : V → ℕ)
    (keep : V → Prop) (r L : ℕ) (tall : Finset V)
    (hr : 0 < r) (hL : L ≤ tall.card)
    (diag : ∀ x, d x x = 0) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (step : ∀ k, d (w k) (w (k+1)) ≤ 1)
    (visit : ∀ x, keep x → ∃ j ≤ 2*L, w j = x)
    (split : ∀ v, keep v ∨ ∃ p u, keep p ∧ d p u ≤ 1 ∧ H u < r ∧ d u v ≤ H u)
    (hex : ∃ n, ∃ S : Finset V, S.card = n ∧ ∀ v, ∃ c ∈ S, d c v ≤ 2*r) :
    r * coverNumber d (2*r) hex ≤ r+2*tall.card := by
  classical
  obtain ⟨S,hS,hs⟩ := cover_of_retained_walk d w H keep r L tall hr hL diag tri step visit split
  have hmin : coverNumber d (2*r) hex ≤ S.card := Nat.find_min' hex ⟨S,rfl,hS⟩
  exact le_trans (Nat.mul_le_mul_left r hmin) hs

#print axioms coverNumber_bound
#print axioms cover_of_retained_walk
#print axioms sampled_fringe_cover
end FringePruning
