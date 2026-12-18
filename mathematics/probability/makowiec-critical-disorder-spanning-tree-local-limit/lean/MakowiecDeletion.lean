import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
namespace MakowiecDeletion
open scoped BigOperators
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] ℝ

def score (A : Form V) (x : V →ₗ[ℝ] ℝ) (v : V) := 2*x v-A v v

theorem complete_square (A : Form V) (x : V →ₗ[ℝ] ℝ)
    (sym : ∀ v w, A v w = A w v) (u : V)
    (solve : ∀ v, A u v = x v) (v : V) :
    score A x v = x u - A (v-u) (v-u) := by
  have h := sym v u
  rw [solve] at h
  unfold score
  simp only [map_sub, LinearMap.sub_apply, solve, h]
  ring

def deleted {E : Type*} (edges : Finset E) (b : E → V →ₗ[ℝ] ℝ) : Form V :=
  ∑ e ∈ edges, (b e).smulRight (b e)

theorem deleted_apply {E : Type*} (edges : Finset E)
    (b : E → V →ₗ[ℝ] ℝ) (v w : V) :
    deleted edges b v w = ∑ e ∈ edges, b e v * b e w := by
  simp [deleted, LinearMap.sum_apply, smul_eq_mul]

theorem finite_deletion {E : Type*} (edges : Finset E)
    (b : E → V →ₗ[ℝ] ℝ) (L₀ N : Form V) (ε : ℝ) (hε : 0 < ε)
    (hs : ∀ v w, L₀ v w = L₀ w v) (hn : ∀ v w, N v w = N w v)
    (hp : ∀ v, 0 ≤ L₀ v v) (hq : ∀ v, 0 ≤ N v v)
    (x : V →ₗ[ℝ] ℝ) (u₀ u : V)
    (solve₀ : ∀ v, L₀ u₀ v + ε*N u₀ v = x v)
    (solve : ∀ v, L₀ u v + ε*N u v + (∑ e ∈ edges, b e u * b e v) = x v) :
    0 ≤ x (u₀-u) ∧ x (u₀-u) ≤ ∑ e ∈ edges, (b e u₀)^2 := by
  let A₀ : Form V := L₀ + ε • N
  let A := A₀ + deleted edges b
  have hA₀ (v w : V) : A₀ v w = L₀ v w + ε*N v w := by simp [A₀, smul_eq_mul]
  have hA (v w : V) : A v w = A₀ v w + ∑ e ∈ edges, b e v * b e w := by
    simp [A, deleted_apply]
  have hd (v : V) : 0 ≤ ∑ e ∈ edges, b e v * b e v :=
    Finset.sum_nonneg fun e _ => mul_self_nonneg _
  have p₀ (v : V) : 0 ≤ A₀ v v := by
    rw [hA₀]; exact add_nonneg (hp v) (mul_nonneg hε.le (hq v))
  have p (v : V) : 0 ≤ A v v := by rw [hA]; exact add_nonneg (p₀ _) (hd _)
  have s₀ (v w : V) : A₀ v w = A₀ w v := by simp only [hA₀, hs v w, hn v w]
  have s (v w : V) : A v w = A w v := by
    simp only [hA, s₀ v w, mul_comm (b _ v) (b _ w)]
  have z₀ (v : V) : A₀ u₀ v = x v := by rw [hA₀, solve₀]
  have z (v : V) : A u v = x v := by rw [hA, hA₀, solve]
  have opt₀ (v : V) : score A₀ x v ≤ x u₀ := by
    rw [complete_square _ _ s₀ _ z₀]; linarith [p₀ (v-u₀)]
  have opt (v : V) : score A x v ≤ x u := by
    rw [complete_square _ _ s _ z]; linarith [p (v-u)]
  have delta (v : V) : score A x v = score A₀ x v - ∑ e ∈ edges, b e v*b e v := by
    unfold score
    rw [hA]
    ring
  have hu : score A x u = x u := by unfold score; rw [z]; ring
  have hu₀ : score A₀ x u₀ = x u₀ := by unfold score; rw [z₀]; ring
  have low := opt₀ u
  have hfull := delta u
  have up := opt u₀
  rw [delta, hu₀] at up
  rw [map_sub]
  simp only [pow_two]
  constructor <;> linarith [hd u]
#print axioms complete_square
#print axioms deleted_apply
#print axioms finite_deletion
end MakowiecDeletion
