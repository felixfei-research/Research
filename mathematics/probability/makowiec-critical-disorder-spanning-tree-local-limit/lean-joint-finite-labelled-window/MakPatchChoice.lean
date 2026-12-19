import MakPWITLaw
import Mathlib.MeasureTheory.MeasurableSpace.Basic

open MeasureTheory Set
namespace MakWindow

/-- Measurable choice among countably many exact finite-graph relabellings.
Default is used only if no admissible index exists. -/
noncomputable def firstGood {Ω : Type*} (P : Ω → ℕ → Prop) (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ i, P ω i then Nat.find h + 1 else 0

theorem firstGood_spec {Ω : Type*} (P : Ω → ℕ → Prop) (ω : Ω)
    (h : ∃ i, P ω i) : P ω (firstGood P ω - 1) := by
  classical
  unfold firstGood
  rw [dif_pos h, Nat.add_sub_cancel]
  exact Nat.find_spec h

theorem firstGood_event {Ω : Type*} (P : Ω → ℕ → Prop) (ω : Ω) (i : ℕ) :
    firstGood P ω = i+1 ↔ P ω i ∧ ∀ j < i, ¬P ω j := by
  classical
  unfold firstGood
  split_ifs with h
  · constructor
    · intro hi
      have he : Nat.find h = i := Nat.add_right_cancel hi
      exact ⟨he ▸ Nat.find_spec h,fun j hj => Nat.find_min h (he.symm ▸ hj)⟩
    · rintro ⟨hp,hm⟩
      exact congrArg (fun z : ℕ => z+1) (le_antisymm (Nat.find_min' h hp)
        (not_lt.mp fun hh => hm _ hh (Nat.find_spec h)))
  · constructor
    · simp
    · exact fun hh => (h ⟨i,hh.1⟩).elim

theorem firstGood_measurable {Ω : Type*} [MeasurableSpace Ω]
    (P : Ω → ℕ → Prop) (hm : ∀ i, MeasurableSet {ω | P ω i}) :
    Measurable (firstGood P) := by
  apply measurable_to_countable'
  intro i
  cases i with
  | zero =>
    have he : (firstGood P) ⁻¹' {0} = (⋃ i : ℕ,{ω | P ω i})ᶜ := by
      ext ω
      classical
      simp only [mem_preimage,mem_singleton_iff,mem_compl_iff,mem_iUnion,mem_setOf_eq]
      unfold firstGood
      split_ifs with h <;> simp [h]
    rw [he]
    exact (MeasurableSet.iUnion hm).compl
  | succ i =>
    have he : (firstGood P) ⁻¹' {i+1} = {ω | P ω i} ∩
        (⋃ j : ℕ, ⋃ _ : j < i,{ω | P ω j})ᶜ := by
      ext ω
      simp only [mem_preimage,mem_singleton_iff,firstGood_event,mem_inter_iff,mem_setOf_eq,
        mem_compl_iff,mem_iUnion,not_exists]
    rw [he]
    exact (hm i).inter (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hm j).compl

end MakWindow
