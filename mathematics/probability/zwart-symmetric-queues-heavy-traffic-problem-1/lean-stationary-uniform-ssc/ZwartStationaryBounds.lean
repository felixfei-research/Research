import ZwartGrid
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic
open Finset Set MeasureTheory Filter
open scoped BigOperators ENNReal
namespace ZwartStationary
variable {I Ω : Type*} [DecidableEq I] [MeasurableSpace Ω]

noncomputable def Trace.bigMass (X : Trace I) (b t : ℝ) : ℝ :=
  ∑ i ∈ X.active t, if b < X.residual i t then X.residual i t else 0

noncomputable def Trace.truncMass (X : Trace I) (b t : ℝ) : ℝ :=
  ∑ i ∈ X.active t, min b (X.residual i t)

theorem trunc_workload_bounds (X : Trace I) {b t : ℝ} (hb : 0 ≤ b) :
    0 ≤ X.workload t - X.truncMass b t ∧
    X.workload t - X.truncMass b t ≤ X.bigMass b t := by
  unfold Trace.workload Trace.truncMass Trace.bigMass
  rw [← sum_sub_distrib]
  constructor
  · exact sum_nonneg (fun i _ => sub_nonneg.mpr (min_le_right _ _))
  · apply sum_le_sum
    intro i hi
    split_ifs with h
    · rw [min_eq_left h.le]
      linarith
    · rw [min_eq_right (le_of_not_gt h)]
      simp

theorem initial_exceeds_or_mark (X : Trace I) {K t : ℝ} (ht : 0 ≤ t)
    (h : (X.post K t).Nonempty) :
    (X.post K 0).Nonempty ∨ (X.eligible K t).Nonempty := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨hj, hb, hl, hr⟩ := mem_filter.mp hi
  by_cases hp : 0 < X.birth i
  · exact Or.inr ⟨i, mem_filter.mpr ⟨hj, hp, hb, hr.trans_le (X.mark_bound i hj t hb)⟩⟩
  · exact Or.inl ⟨i, mem_filter.mpr ⟨hj, le_of_not_gt hp, ht.trans_lt hl,
      hr.trans_le (X.decreasing i hj ht)⟩⟩

theorem maximal_count_probability (μ : Measure Ω) (X : Ω → Trace I)
    (K T : ℝ) (m : ℕ) :
    μ {x | ∃ t ∈ Icc 0 T, m + 1 < ((X x).post K t).card} ≤
    μ {x | m < ((X x).post K 0).card} +
      μ {x | ∃ i ∈ (X x).eligible K T, m < ((X x).pre K ((X x).birth i)).card} := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x hx
  obtain ⟨t, ht, hq⟩ := hx
  rcases event_time_count (X x) K t ht.1 with h | ⟨i, hi, h⟩
  · exact Or.inl (show m < ((X x).post K 0).card by omega)
  · obtain ⟨hj, hp, hh, hK⟩ := mem_filter.mp hi
    exact Or.inr ⟨i, mem_filter.mpr ⟨hj, hp, hh.trans ht.2, hK⟩, by omega⟩

theorem grid_endpoint_error (X : Trace I) {e er b t B M D : ℝ}
    (hb : 0 ≤ b) (hde : 0 ≤ e - er)
    (htr : |X.truncMass b t - er * ((X.active t).card : ℝ)| ≤ D)
    (hcap : ((X.active t).card : ℝ) ≤ M)
    (hbig : X.bigMass b t ≤ B) :
    |X.workload t - e * ((X.active t).card : ℝ)| ≤ D + B + (e-er)*M := by
  have ht := trunc_workload_bounds X (t := t) hb
  have hm := mul_le_mul_of_nonneg_left hcap hde
  have hq : 0 ≤ (e-er) * ((X.active t).card : ℝ) := mul_nonneg hde (by positivity)
  have hB : 0 ≤ B := ht.1.trans (ht.2.trans hbig)
  rw [abs_le] at htr ⊢
  constructor <;> nlinarith only [ht.1, ht.2, hbig, htr.1, htr.2, hm, hq, hB]
end ZwartStationary
