import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
open Finset
namespace ZwartStationary

variable {I : Type*} [DecidableEq I]

structure Trace (I : Type*) where
  jobs : Finset I
  birth : I → ℝ
  leave : I → ℝ
  mark : I → ℝ
  residual : I → ℝ → ℝ
  birth_nonneg : ∀ i ∈ jobs, 0 ≤ birth i
  mark_bound : ∀ i ∈ jobs, ∀ t, birth i ≤ t → residual i t ≤ mark i
  decreasing : ∀ i ∈ jobs, Antitone (residual i)
  no_simultaneous : ∀ i ∈ jobs, ∀ j ∈ jobs, 0 < birth i →
    birth i = birth j → i = j

noncomputable def Trace.post (X : Trace I) (K t : ℝ) : Finset I :=
  X.jobs.filter fun i => X.birth i ≤ t ∧ t < X.leave i ∧ K < X.residual i t

noncomputable def Trace.pre (X : Trace I) (K t : ℝ) : Finset I :=
  X.jobs.filter fun i => X.birth i < t ∧ t ≤ X.leave i ∧ K < X.residual i t

noncomputable def Trace.eligible (X : Trace I) (K t : ℝ) : Finset I :=
  X.jobs.filter fun i => 0 < X.birth i ∧ X.birth i ≤ t ∧ K < X.mark i

theorem event_time_count (X : Trace I) (K t : ℝ) (ht : 0 ≤ t) :
    (X.post K t).card ≤ (X.post K 0).card ∨
    ∃ i ∈ X.eligible K t, (X.post K t).card ≤ (X.pre K (X.birth i)).card + 1 := by
  classical
  by_cases hE : (X.eligible K t).Nonempty
  · obtain ⟨s, hs, hmax⟩ := (X.eligible K t).exists_max_image X.birth hE
    have hs' := mem_filter.mp hs
    refine Or.inr ⟨s, hs, ?_⟩
    have hsub : X.post K t ⊆ insert s (X.pre K (X.birth s)) := by
      intro i hi
      obtain ⟨hij, hib, hil, hir⟩ := mem_filter.mp hi
      by_cases he : i = s
      · simpa [he] using (mem_insert_self s (X.pre K (X.birth s)))
      have hb : X.birth i < X.birth s := by
        have hle : X.birth i ≤ X.birth s := by
          by_cases hip : 0 < X.birth i
          · exact hmax i (mem_filter.mpr ⟨hij, hip, hib,
              hir.trans_le (X.mark_bound i hij t hib)⟩)
          · exact (le_of_not_gt hip).trans hs'.2.1.le
        exact lt_of_le_of_ne hle (fun hsame =>
          he ((X.no_simultaneous s hs'.1 i hij hs'.2.1 hsame.symm).symm))
      exact mem_insert_of_mem (mem_filter.mpr ⟨hij, hb, hs'.2.2.1.trans hil.le,
        hir.trans_le (X.decreasing i hij hs'.2.2.1)⟩)
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · refine Or.inl (card_le_card ?_)
    intro i hi
    obtain ⟨hij, hib, hil, hir⟩ := mem_filter.mp hi
    have hb : X.birth i ≤ 0 := by
      by_contra! hp
      exact hE ⟨i, mem_filter.mpr ⟨hij, hp, hib, hir.trans_le (X.mark_bound i hij t hib)⟩⟩
    exact mem_filter.mpr ⟨hij, hb, ht.trans_lt hil, hir.trans_le (X.decreasing i hij ht)⟩
end ZwartStationary
