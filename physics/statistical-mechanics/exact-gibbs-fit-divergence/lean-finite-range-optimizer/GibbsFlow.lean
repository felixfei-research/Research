import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic
open scoped BigOperators
namespace GibbsFit
variable {E V : Type*} [Fintype E] [Fintype V] [DecidableEq V]
def outflow (s : E → V) (q : E → ℝ) (v : V) :=
  ∑ e : E, if s e = v then q e else 0
def Flow (s t : E → V) (q : E → ℝ) : Prop :=
  (∀ e, 0 ≤ q e) ∧ (∑ e, q e) = 1 ∧ ∀ v, outflow s q v = outflow t q v
def mean (q f : E → ℝ) : ℝ := ∑ e, q e * f e

theorem full_support_strict_descent {s t : E → V} {r q f : E → ℝ}
    (hr : Flow s t r) (hrp : ∀ e, 0 < r e) (hq : Flow s t q)
    (hneq : mean q f ≠ mean r f) :
    ∃ p, Flow s t p ∧ (∀ e, 0 < p e) ∧ mean p f < mean r f := by
  classical
  have hne : Nonempty E := by
    by_contra h
    haveI : IsEmpty E := not_nonempty_iff.mp h
    simpa using hr.2.1
  let e₀ : E := Classical.choice hne
  let m : ℝ := Finset.univ.inf' ⟨e₀,Finset.mem_univ _⟩ r
  have hm : 0 < m := (Finset.lt_inf'_iff _).mpr (fun e _ => hrp e)
  have hmle (e : E) : m ≤ r e := Finset.inf'_le _ (Finset.mem_univ e)
  let B : ℝ := 1 + ∑ e, |q e - r e|
  have hB : 0 < B := by
    have : 0 ≤ ∑ e : E, |q e - r e| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp [B]; linarith
  have hbound (e : E) : |q e - r e| < B := by
    have hb : |q e - r e| ≤ ∑ x : E, |q x - r x| :=
      Finset.single_le_sum (f := fun x => |q x - r x|) (fun _ _ => abs_nonneg _) (Finset.mem_univ e)
    dsimp [B]; linarith
  let σ : ℝ := if mean q f < mean r f then 1 else -1
  have hσ : |σ| = 1 := by dsimp [σ]; split <;> norm_num
  let a : ℝ := σ * (m / (2 * B))
  let p : E → ℝ := fun e => r e + a * (q e - r e)
  have hp (e : E) : 0 < p e := by
    have hpos : 0 < m / (2 * B) := by positivity
    have ha : |a * (q e - r e)| < m / 2 := by
      rw [abs_mul]
      have ha' : |a| = m / (2 * B) := by
        dsimp [a]; rw [abs_mul, hσ, one_mul, abs_of_pos hpos]
      rw [ha']
      calc
        m / (2 * B) * |q e - r e| < m / (2 * B) * B :=
          mul_lt_mul_of_pos_left (hbound e) hpos
        _ = m / 2 := by field_simp
    have hh := neg_abs_le (a * (q e - r e))
    have hh' := hmle e
    dsimp [p]; linarith
  refine ⟨p, ⟨(fun e => (hp e).le), ?_, ?_⟩, hp, ?_⟩
  · simp only [p, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      hr.2.1, hq.2.1, sub_self, mul_zero, add_zero]
  · intro v
    have hout (z : E → V) :
        outflow z p v = outflow z r v + a * (outflow z q v - outflow z r v) := by
      unfold outflow
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : z e = v <;> simp [he, p]
    rw [hout s, hout t, hr.2.2 v, hq.2.2 v]
  · have hmean : mean p f = mean r f + a * (mean q f - mean r f) := by
      unfold mean
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro; intro
      dsimp [p]
      ring
    rw [hmean, add_lt_iff_neg_left]
    have hh : 0 < m / (2 * B) := by positivity
    dsimp [a, σ]
    split
    · exact mul_neg_of_pos_of_neg (by simpa using hh) (sub_neg.mpr ‹_›)
    · have hd : 0 < mean q f - mean r f := sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt ‹_›) (Ne.symm hneq))
      exact mul_neg_of_neg_of_pos (by simpa using neg_lt_zero.mpr hh) hd
end GibbsFit
