import LondonAssembly
open Finset Metric
open scoped BigOperators
namespace LondonUniform
noncomputable section
variable {I : Type*} [LinearOrder I]

def pairLabel (e : I × I) : Finset I := {e.1,e.2}

theorem edge_mem {F : Finset I} {e : I × I} :
    e ∈ edges F ↔ e.1∈F ∧ e.2∈F ∧ e.1<e.2 := by
  change e ∈ (F ×ˢ F).filter (fun e=>e.1<e.2) ↔ _
  rw [mem_filter,Finset.mem_product,and_assoc]

theorem pairLabel_injOn (F : Finset I) : Set.InjOn pairLabel (edges F : Set (I × I)) := by
  intro e he f hf h
  have he' := (edge_mem.1 he).2.2
  have hf' := (edge_mem.1 hf).2.2
  have h₁ : e.1∈pairLabel f := h ▸ (by simp [pairLabel] : e.1∈pairLabel e)
  have h₂ : e.2∈pairLabel f := h ▸ (by simp [pairLabel] : e.2∈pairLabel e)
  simp only [pairLabel,mem_insert,mem_singleton] at h₁ h₂
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂
  · exact (he'.ne (h₁.trans h₂.symm)).elim
  · exact Prod.ext h₁ h₂
  · exact (not_lt_of_ge hf'.le (by simpa only [h₁,h₂] using he')).elim
  · exact (he'.ne (h₁.trans h₂.symm)).elim

theorem local_pair_labels [hn : Nonempty I] (F : Finset I) (x : I → E3) :
    ∃ left right : Finset I→I, let s := (edges F).image pairLabel
      (∀ e∈s,e.card=2 ∧ left e∈F ∧ right e∈F ∧ left e < right e ∧ e={left e,right e}) ∧
      ((∑ e∈s,(dist (x (left e)) (x (right e))^6)⁻¹)=W6 F x) ∧ s.card≤F.card^2 := by
  classical
  let f (a : Finset I) : I×I := if he : a ∈ (edges F).image pairLabel then
      Classical.choose (mem_image.1 he) else (Classical.choice hn,Classical.choice hn)
  have hf (a : Finset I) (ha : a∈(edges F).image pairLabel) :
      f a∈edges F ∧ pairLabel (f a)=a := by
    unfold f
    rw [dif_pos ha]
    exact Classical.choose_spec (mem_image.1 ha)
  have hfe (e : I×I) (he : e∈edges F) : f (pairLabel e)=e := by
    obtain ⟨hm,hh⟩ := hf _ (mem_image_of_mem _ he)
    exact pairLabel_injOn F hm he hh
  refine ⟨fun a=>(f a).1,fun a=>(f a).2,?_,?_,?_⟩
  · intro a ha
    obtain ⟨hm,hh⟩ := hf _ ha
    obtain ⟨hi,hj,hij⟩ := edge_mem.1 hm
    refine ⟨?_,hi,hj,hij,hh.symm⟩
    rw [← hh]
    simp [pairLabel,hij.ne]
  · rw [sum_image (pairLabel_injOn F)]
    exact sum_congr rfl fun e he => by dsimp only; rw [hfe e he]; rfl
  · calc
      _ ≤ (edges F).card := card_image_le
      _ ≤ (F ×ˢ F).card := card_le_card (filter_subset ..)
      _ = _ := by rw [card_product,pow_two]


#print axioms local_pair_labels
end
end LondonUniform
