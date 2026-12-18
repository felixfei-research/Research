import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

open scoped BigOperators
namespace ChargeReindex

noncomputable def moment (G : ℝ → ℝ) (N j : ℕ) (a : ℝ) : ℝ :=
  G ((j:ℝ)+1-a) * (N.factorial:ℝ) /
    (G ((N:ℝ)+1-a) * (j.factorial:ℝ))

theorem ratio (G : ℝ → ℝ) (hG : ∀ t, 0 < t → 0 < G t)
    {N j m : ℕ} (hm : m ≤ j) (hj : j < N) {β : ℝ} (hβ : β < 1) :
    moment G N j ((m:ℝ)+β) / moment G (N-m) (j-m) β =
      (N.descFactorial m:ℝ) * ((j-m).factorial:ℝ) / (j.factorial:ℝ) := by
  have hmN : m ≤ N := hm.trans hj.le
  have hargj : (j:ℝ)+1-((m:ℝ)+β) = ((j-m:ℕ):ℝ)+1-β := by
    rw [Nat.cast_sub hm]
    ring
  have hargN : (N:ℝ)+1-((m:ℝ)+β) = ((N-m:ℕ):ℝ)+1-β := by
    rw [Nat.cast_sub hmN]
    ring
  have hGj : 0 < G (((j-m:ℕ):ℝ)+1-β) :=
    hG _ (by linarith [Nat.cast_nonneg (α := ℝ) (j-m)])
  have hGN : 0 < G (((N-m:ℕ):ℝ)+1-β) :=
    hG _ (by linarith [Nat.cast_nonneg (α := ℝ) (N-m)])
  have hN : 0 < ((N-m).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (N-m)
  have hjf : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hfact := congrArg (fun n : ℕ => (n:ℝ)) (Nat.factorial_mul_descFactorial hmN)
  push_cast at hfact
  unfold moment
  rw [hargj, hargN, ← hfact]
  field_simp [hGj.ne', hGN.ne', hN.ne', hjf.ne']

theorem product_ratio (G : ℝ → ℝ) (hG : ∀ t, 0<t → 0<G t)
    (N m : ℕ) (β : ℝ) (hβ : β < 1) :
    (∏ j ∈ (Finset.range N).filter (m ≤ ·), moment G N j ((m:ℝ)+β) / moment G (N-m) (j-m) β) =
    ∏ j ∈ (Finset.range N).filter (m ≤ ·), (N.descFactorial m:ℝ) * ((j-m).factorial:ℝ) / (j.factorial:ℝ) := by
  apply Finset.prod_congr rfl
  intro j hj
  exact ratio G hG (Finset.mem_filter.mp hj).2 (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) hβ

end ChargeReindex
#print axioms ChargeReindex.ratio
#print axioms ChargeReindex.product_ratio
