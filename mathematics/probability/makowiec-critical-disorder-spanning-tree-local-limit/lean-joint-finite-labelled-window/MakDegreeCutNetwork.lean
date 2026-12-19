import MakCutNetworks
import MakPhysicalIncidence
open Finset Set
namespace MakWindow
open WiredTransfer (Network)

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

def degreeKeep (N : Network V E) (low : E→Prop) (d : V→ℕ) (D : ℕ) (e : E) : Prop :=
  low e ∧ d (N.head e)≤D ∧ d (N.tail e)≤D

theorem degree_keep_good_vertex (N : Network V E) (low : E→Prop)
    (d : V→ℕ) (D : ℕ) (i : V) (e : E) (he : degreeKeep N low d D e)
    (hi : N.head e=i ∨ N.tail e=i) : d i≤D := by
  rcases hi with h|h
  · rw [← h]; exact he.2.1
  · rw [← h]; exact he.2.2

/-- Physical degree cutoff: a cost-retained edge survives if both endpoints
have low-cost degree ≤D, without altering its incidence or conductance. -/
noncomputable def physicalDegreeCut (N : Network V E) (low : E→Prop)
    (inc : V→Finset E) (D : ℕ) :
    Network V {e // degreeKeep N low (fun i => (inc i).card) D e} :=
  subNetwork N _

noncomputable def physicalDegreeBound (N : Network V E) (low : E→Prop)
    (inc : V→Finset E) (D : ℕ)
    (hInc : ∀ i e, e∈inc i ↔ low e ∧ (N.head e=i ∨ N.tail e=i))
    (hC : ∀ e, low e → N.conductance e≤1) :
    BoundedIncidence (physicalDegreeCut N low inc D) := by
  classical
  let P := degreeKeep N low (fun i => (inc i).card) D
  let S : V→Finset {e // P e} := fun i => (inc i).subtype P
  have hExact (i) (e : {e // P e}) :
      e∈S i ↔ N.head e.val=i ∨ N.tail e.val=i := by
    change e∈(inc i).subtype P ↔ _
    rw [mem_subtype,hInc]
    exact ⟨And.right,fun he => ⟨e.property.1,he⟩⟩
  refine ⟨S,hExact,D,by positivity,?_⟩
  intro i
  change (∑ e∈S i, N.conductance e.val) ≤ D
  by_cases h : (S i).Nonempty
  · obtain ⟨e,he⟩ := h
    have hD := degree_keep_good_vertex N low _ D i e.val e.property ((hExact i e).mp he)
    have hcap : (S i).card ≤ (inc i).card := card_le_card_of_injOn (fun z => z.val)
      (fun j hj => mem_subtype.mp hj) (fun a _ b _ hh => Subtype.ext hh)
    calc
      _ ≤ ∑ _e∈S i,(1:ℝ) := sum_le_sum fun e _ => hC e.val e.property.1
      _ = (S i).card := by simp
      _ ≤ _ := Nat.cast_le.mpr (hcap.trans hD)
  · have he : S i=∅ := not_nonempty_iff_eq_empty.mp h
    simp [he]

end MakWindow
