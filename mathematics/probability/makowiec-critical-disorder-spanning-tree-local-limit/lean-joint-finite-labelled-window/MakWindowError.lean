import Mathlib.Combinatorics.SimpleGraph.Walk
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace MakWindow
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Localized mass transport: root errors control errors visible in a window,
without any bound on the untruncated second moment of the window sizes. -/
theorem finite_bad_window
    (B B₂ : V → Finset V) (hSym : ∀ x y, y ∈ B x → x ∈ B y)
    (hIncl : ∀ x y, y ∈ B x → B y ⊆ B₂ x)
    (bad : V → Bool) (M : ℕ) :
    (∑ x : V, if (B₂ x).card ≤ M ∧ ∃ y ∈ B x, bad y = true then 1 else 0)
      ≤ M * (∑ y : V, if bad y = true then 1 else 0) := by
  classical
  let w : V → V → ℕ := fun x y =>
    if y ∈ B x ∧ (B₂ x).card ≤ M ∧ bad y = true then 1 else 0
  calc
    _ ≤ ∑ x : V, ∑ y : V, w x y := by
      apply sum_le_sum
      intro x _
      split_ifs with h
      · obtain ⟨hM,y,hy,hb⟩ := h
        have hw : w x y = 1 := if_pos ⟨hy,hM,hb⟩
        simpa only [hw] using
          (single_le_sum (f := w x) (s := univ) (fun i _ => Nat.zero_le (w x i)) (mem_univ y))
      · exact Nat.zero_le _
    _ = ∑ y : V, ∑ x : V, w x y := sum_comm
    _ ≤ ∑ y : V, M * (if bad y = true then 1 else 0) := by
      apply sum_le_sum
      intro y _
      by_cases hb : bad y = true
      · rw [if_pos hb, mul_one]
        by_cases h : ∃ x, y ∈ B x ∧ (B₂ x).card ≤ M
        · obtain ⟨x,hxy,hM⟩ := h
          have hyM : (B y).card ≤ M := (card_le_card (hIncl x y hxy)).trans hM
          apply le_trans _ hyM
          have hCard : (∑ _i ∈ B y, (1:ℕ)) = (B y).card := by simp
          rw [← hCard]
          rw [← sum_filter]
          change ∑ i ∈ univ.filter (fun i => y ∈ B i ∧ (B₂ i).card ≤ M ∧ bad y = true), (1:ℕ) ≤ _
          apply sum_le_sum_of_subset_of_nonneg
          · intro i hi
            exact hSym i y (mem_filter.mp hi).2.1
          · simp
        · have : ∀ x, ¬ (y ∈ B x ∧ (B₂ x).card ≤ M ∧ bad y = true) :=
            fun x hx => h ⟨x,hx.1,hx.2.1⟩
          simp [w, this]
      · simp [w, hb]
    _ = _ := (mul_sum ..).symm

end MakWindow

namespace MakWindow
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def walkBall (G : SimpleGraph V) (r : ℕ) (x : V) : Finset V := by
  classical
  exact univ.filter (fun y => ∃ w : G.Walk x y, w.length ≤ r)

theorem mem_walkBall {G : SimpleGraph V} {r : ℕ} {x y : V} :
    y ∈ walkBall G r x ↔ ∃ w : G.Walk x y, w.length ≤ r := by
  classical
  simp [walkBall]

theorem finite_graph_bad_window (G : SimpleGraph V) (r M : ℕ) (bad : V → Bool) :
    (∑ x : V, if (walkBall G (r+r) x).card ≤ M ∧
      ∃ y ∈ walkBall G r x, bad y = true then 1 else 0)
      ≤ M * (∑ y : V, if bad y = true then 1 else 0) := by
  apply finite_bad_window (walkBall G r) (walkBall G (r+r)) _ _ bad M
  · intro x y h
    obtain ⟨w,hw⟩ := mem_walkBall.mp h
    exact mem_walkBall.mpr ⟨w.reverse, by simpa using hw⟩
  · intro x y h z hz
    obtain ⟨p,hp⟩ := mem_walkBall.mp h
    obtain ⟨q,hq⟩ := mem_walkBall.mp hz
    exact mem_walkBall.mpr ⟨p.append q, by simpa using Nat.add_le_add hp hq⟩

end MakWindow
