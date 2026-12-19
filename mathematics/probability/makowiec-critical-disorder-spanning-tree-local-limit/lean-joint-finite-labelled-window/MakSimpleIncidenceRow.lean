import MakDegreeCutNetwork
import MakPatchRows

open Finset
namespace MakWindow
open WiredTransfer (Network)

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

def joins (N : Network V E) (i j : V) (e : E) : Prop :=
  N.head e=i ∧ N.tail e=j ∨ N.tail e=i ∧ N.head e=j

theorem BoundedIncidence.c_single {N : Network V E} (T : BoundedIncidence N)
    (i j : V) (e : E) (he : joins N i j e)
    (hu : ∀ f, joins N i j f → f=e) :
    T.c i j = N.conductance e := by
  classical
  have hh := (other_iff N T i j e).mpr he
  unfold BoundedIncidence.c
  rw [sum_eq_single e]
  · simp [hh.2]
  · intro f hf hne
    apply if_neg
    intro hz
    exact hne (hu f ((other_iff N T i j f).mp ⟨hf,hz⟩))
  · exact fun h => (h hh.1).elim

theorem BoundedIncidence.c_zero {N : Network V E} (T : BoundedIncidence N)
    (i j : V) (h : ¬∃ e, joins N i j e) :
    T.c i j = 0 := by
  classical
  unfold BoundedIncidence.c
  apply sum_eq_zero
  intro e he
  apply if_neg
  intro he'
  exact h ⟨e,(other_iff N T i j e).mp ⟨he,he'⟩⟩

theorem BoundedIncidence.mem_nbr_iff {N : Network V E} (T : BoundedIncidence N)
    (i j : V) : j∈T.nbr i ↔ ∃ e,joins N i j e := by
  classical
  simp only [BoundedIncidence.nbr, mem_image, joins,other_iff]

theorem physical_mask_coefficient (N : Network V E) (P : E→Prop)
    (T : BoundedIncidence (subNetwork N P)) (i j : V)
    (hu : ∀ e e',joins N i j e → joins N i j e' → e=e')
    (e : E) (he : joins N i j e) [Decidable (P e)] :
    T.c i j = if P e then N.conductance e else 0 := by
  classical
  split_ifs with hp
  · exact T.c_single i j ⟨e,hp⟩ he
      (fun f hf => Subtype.ext (hu f.val e hf he))
  · apply T.c_zero
    rintro ⟨f,hf⟩
    exact hp (hu f.val e hf he ▸ f.property)

end MakWindow
