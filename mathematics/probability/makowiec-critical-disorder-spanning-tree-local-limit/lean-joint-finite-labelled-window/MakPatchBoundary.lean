import MakActualRelabel
open Finset Set
namespace MakWindow
variable {V : Type*}

theorem walk_reach_one_more (G : SimpleGraph V) (r : ℕ) {u v w : V}
    (h : ∃ p : G.Walk u v, p.length≤r) (hAdj : G.Adj v w) :
    ∃ p : G.Walk u w, p.length≤r+1 := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.concat hAdj, by simpa using Nat.succ_le_succ hp⟩

theorem actualWindow_adj_inside (G : SimpleGraph PWVertex)
    (h : ∀ v,(G.neighborSet v).Finite) (r : ℕ) {u v w : PWVertex}
    (hv : v∈actualWindowBall G h r u) (hAdj : G.Adj v w) :
    w∈actualWindowBall G h (r+1) u :=
  (actual_windowBall_iff G h (r+1) u w).mpr
    (walk_reach_one_more G r ((actual_windowBall_iff G h r u v).mp hv) hAdj)

theorem actualWindow_second_adj_inside (G : SimpleGraph PWVertex)
    (h : ∀ v,(G.neighborSet v).Finite) (r : ℕ) {u v w z : PWVertex}
    (hv : v∈actualWindowBall G h r u) (h₁ : G.Adj v w) (h₂ : G.Adj w z) :
    z∈actualWindowBall G h (r+2) u :=
  actualWindow_adj_inside G h (r+1) (actualWindow_adj_inside G h r hv h₁) h₂

def degreeCutAdj [DecidableEq V] (G : SimpleGraph V) (neigh : V→Finset V) (D : ℕ) (x y : V) : Prop :=
  G.Adj x y ∧ (neigh x).card ≤ D ∧ (neigh y).card ≤ D

theorem degreeCut_from_patch {U V : Type*} [DecidableEq U] [DecidableEq V]
    (G : SimpleGraph U) (H : SimpleGraph V) (e : U ↪ V)
    (A : U→Finset U) (B : V→Finset V) (D : ℕ) {x y : U}
    (ha : G.Adj x y ↔ H.Adj (e x) (e y))
    (hx : (A x).map e = B (e x)) (hy : (A y).map e = B (e y)) :
    degreeCutAdj G A D x y ↔ degreeCutAdj H B D (e x) (e y) := by
  unfold degreeCutAdj
  rw [← hx,← hy,card_map,card_map,ha]

end MakWindow
