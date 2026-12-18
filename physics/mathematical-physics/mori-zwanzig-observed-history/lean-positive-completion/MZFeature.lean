import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

open Set
open scoped BigOperators
namespace MZCompletion

abbrev Word (n d : ℕ) := Fin (n+1) → Fin (d+1)
abbrev Coord (n d : ℕ) := (Fin (n+1) × Fin d) ⊕ (Fin n × Fin d × Fin d)

noncomputable def mark {d : ℕ} (π : Fin (d+1) → ℝ) (j : Fin d) (a : Fin (d+1)) : ℝ :=
  (if a=j.castSucc then 1 else 0) - π j.castSucc

noncomputable def feature {n d : ℕ} (π : Fin (d+1) → ℝ)
    (w : Word n d) : Coord n d → ℝ
  | .inl (i,a) => mark π a (w i)
  | .inr (k,a,b) =>
      ∑ i : Fin (n-k.val), mark π a (w ⟨i.val, by have := i.isLt; omega⟩) *
        mark π b (w ⟨i.val + (k.val+1), by have := i.isLt; omega⟩)

noncomputable def target {n d : ℕ} (q : Word n d → ℝ) (π : Fin (d+1) → ℝ) :
    Coord n d → ℝ := ∑ w, q w • feature π w

theorem compressed {n d : ℕ} (q : Word n d → ℝ) (π : Fin (d+1) → ℝ)
    (hq : ∀ w, 0 ≤ q w) (hqsum : ∑ w, q w = 1) :
    ∃ (W : Type) (inst : Fintype W) (word : W → Word n d) (p : W → ℝ),
      letI : Fintype W := inst
      Fintype.card W ≤ 1+(n+1)*d+n*d^2 ∧
      (∀ w, 0<p w) ∧ ∑ w,p w=1 ∧
      (∑ w, p w • feature π (word w)) = target q π := by
  classical
  let S : Set (Coord n d → ℝ) := Set.range (feature π)
  have hS : target q π ∈ convexHull ℝ S := by
    exact (convex_convexHull ℝ S).sum_mem (fun w _ => hq w) hqsum
      (fun w _ => subset_convexHull ℝ S (mem_range_self w))
  obtain ⟨W,hw,v,p,hr,hi,hp,hpsum,he⟩ :=
    eq_pos_convex_span_of_mem_convexHull hS
  letI : Fintype W := hw
  have hv (w : W) : ∃ u, feature π u = v w := hr (mem_range_self w)
  choose word hword using hv
  refine ⟨W,hw,word,p,?_,hp,hpsum,?_⟩
  · have hh := hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    rw [Module.finrank_fintype_fun_eq_card] at hh
    refine hh.trans_eq ?_
    simp only [Coord,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    ring
  · simpa only [hword] using he

end MZCompletion
