import AABPredictableState
import Mathlib.MeasureTheory.Integral.Prod

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators
noncomputable section
namespace AABFluid
open Classical

variable {E : Type*} [Fintype E]

def beforeJumpSum (T X : E → ℝ) (t : ℝ) : ℝ :=
  ∑ e, if T e < t then X e else 0

theorem finite_strict_order_jump_square (T X : E → ℝ) (hT : Function.Injective T) :
    (∑ e, X e)^2 = 2 * ∑ e, beforeJumpSum T X (T e) * X e + ∑ e, (X e)^2 := by
  let F (e f : E) : ℝ := if T e < T f then X e * X f else 0
  have h (e f : E) : X e * X f = F e f + F f e + if e=f then (X e)^2 else 0 := by
    by_cases hef : e=f
    · subst f
      simp [F,pow_two]
    · have hn : T e ≠ T f := fun eq => hef (hT eq)
      rcases lt_or_gt_of_ne hn with hlt | hlt
      · simp [F,hlt,not_lt_of_ge hlt.le,hef]
      · simp [F,hlt,not_lt_of_ge hlt.le,hef,mul_comm]
  calc
    _ = ∑ e, ∑ f, X e * X f := by rw [pow_two,Finset.sum_mul]; simp_rw [Finset.mul_sum]
    _ = ∑ e, ∑ f, (F e f + F f e + if e=f then (X e)^2 else 0) := by
      simp_rw [← h]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      have hd (e : E) : (∑ f, if e=f then (X e)^2 else 0) = (X e)^2 := by
        rw [Finset.sum_eq_single e]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · simp
      have hf (e : E) : (∑ f, F f e) = beforeJumpSum T X (T e) * X e := by
        unfold beforeJumpSum
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro f _
        by_cases hf : T f < T e <;> simp [F,hf]
      simp_rw [hd]
      rw [show ∑ e, ∑ f, F e f = ∑ e, ∑ f, F f e from Finset.sum_comm]
      simp_rw [hf]
      ring_nf

#print axioms finite_strict_order_jump_square
end AABFluid
