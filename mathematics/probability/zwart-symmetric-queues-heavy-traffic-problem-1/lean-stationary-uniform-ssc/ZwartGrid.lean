import ZwartEventTime
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs
open Finset
open scoped BigOperators
namespace ZwartStationary
variable {I : Type*} [DecidableEq I]
noncomputable def Trace.active (X : Trace I) (t : ℝ) : Finset I :=
  X.jobs.filter fun i => X.birth i ≤ t ∧ t < X.leave i
noncomputable def Trace.arrivals (X : Trace I) (s t : ℝ) : Finset I :=
  X.jobs.filter fun i => s < X.birth i ∧ X.birth i ≤ t

theorem queue_increment (X : Trace I) {s t : ℝ} (hst : s ≤ t) :
    (X.active t).card ≤ (X.active s).card + (X.arrivals s t).card := by
  have hsub : X.active t ⊆ X.active s ∪ X.arrivals s t := by
    intro i hi
    obtain ⟨hij, hib, hil⟩ := mem_filter.mp hi
    by_cases hbis : X.birth i ≤ s
    · exact mem_union_left _ (mem_filter.mpr ⟨hij, hbis, hst.trans_lt hil⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hij, lt_of_not_ge hbis, hib⟩)
  exact (card_le_card hsub).trans (card_union_le _ _)

noncomputable def Trace.workload (X : Trace I) (t : ℝ) : ℝ :=
  ∑ i ∈ X.active t, X.residual i t

theorem grid_error (X : Trace I) {e s t u γ ω A : ℝ}
    (he : 0 ≤ e) (hst : s ≤ t) (htu : t ≤ u)
    (hs : |X.workload s - e * ((X.active s).card : ℝ)| ≤ γ)
    (hu : |X.workload u - e * ((X.active u).card : ℝ)| ≤ γ)
    (hws : |X.workload t - X.workload s| ≤ ω)
    (hwu : |X.workload t - X.workload u| ≤ ω)
    (ha : ((X.arrivals s u).card : ℝ) ≤ A) :
    |X.workload t - e * ((X.active t).card : ℝ)| ≤ γ + ω + e * A := by
  have h₁ := queue_increment X hst
  have h₂ := queue_increment X htu
  have hs' : ((X.active t).card : ℝ) ≤ (X.active s).card + A := by
    have hst' : ((X.active t).card : ℝ) ≤ (X.active s).card + (X.arrivals s t).card := by
      exact_mod_cast h₁
    have hsub : X.arrivals s t ⊆ X.arrivals s u := by
      intro i hi
      obtain ⟨hb, hh, htime⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hb, hh, htime.trans htu⟩
    have hc : ((X.arrivals s t).card : ℝ) ≤ (X.arrivals s u).card := by
      exact_mod_cast card_le_card hsub
    linarith
  have hu' : ((X.active u).card : ℝ) ≤ (X.active t).card + A := by
    have htu' : ((X.active u).card : ℝ) ≤ (X.active t).card + (X.arrivals t u).card := by
      exact_mod_cast h₂
    have hsub : X.arrivals t u ⊆ X.arrivals s u := by
      intro i hi
      obtain ⟨hb, hh, htime⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hb, hst.trans_lt hh, htime⟩
    have hc : ((X.arrivals t u).card : ℝ) ≤ (X.arrivals s u).card := by
      exact_mod_cast card_le_card hsub
    linarith
  rw [abs_le] at hs hu hws hwu ⊢
  have h₁' := mul_le_mul_of_nonneg_left hs' he
  have h₂' := mul_le_mul_of_nonneg_left hu' he
  rw [mul_add] at h₁' h₂'
  constructor <;> linarith
end ZwartStationary
