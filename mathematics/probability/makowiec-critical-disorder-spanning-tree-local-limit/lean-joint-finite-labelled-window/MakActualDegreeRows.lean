import MakPhysicalRowEndpoints
open Finset
namespace MakWindow
open WiredTransfer (Network)
variable {V E : Type*} [DecidableEq V] [DecidableEq E]

theorem incident_count_matches_neighbors (N : Network V E) (low : E→Prop)
    (inc : V→Finset E) (G : SimpleGraph V) (i : V)
    (hInc : ∀ e,e∈inc i ↔ low e ∧ (N.head e=i ∨ N.tail e=i))
    (hG : ∀ j,G.Adj i j ↔ ∃ e, low e ∧ joins N i j e)
    (hu : ∀ j e f,joins N i j e → joins N i j f → e=f)
    (nz : Finset V) (hn : ∀ j,j∈nz ↔ G.Adj i j) :
    (inc i).card=nz.card := by
  classical
  have ho (e : E) (he : e∈inc i) : joins N i (other N i e) e := by
    have h := ((hInc e).mp he).2
    unfold other joins
    split_ifs <;> grind
  have hb : (inc i).image (other N i)=nz := by
    ext j
    rw [mem_image,hn,hG]
    constructor
    · rintro ⟨e,he,rfl⟩
      exact ⟨e,((hInc e).mp he).1,ho e he⟩
    · rintro ⟨e,hl,hj⟩
      have hh : e∈inc i := (hInc e).mpr ⟨hl,hj.elim (fun x => Or.inl x.1) (fun x => Or.inr x.1)⟩
      refine ⟨e,hh,?_⟩
      unfold other joins at *
      split_ifs <;> grind
  rw [←hb,card_image_of_injOn]
  intro e he f hf h
  exact hu _ e f (ho e he) (h ▸ ho f hf)

end MakWindow
