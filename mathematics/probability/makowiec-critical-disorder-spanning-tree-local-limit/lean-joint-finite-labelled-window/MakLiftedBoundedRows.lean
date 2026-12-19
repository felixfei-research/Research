import MakFullChartRows
open Finset Set
namespace MakWindow
open WiredTransfer (Network)
variable {U V E : Type*} [DecidableEq U] [DecidableEq V] [DecidableEq E]

noncomputable def BoundedIncidence.lift {N : Network U E} (T : BoundedIncidence N) (e : U ↪ V) :
    BoundedIncidence (liftNetwork e N) := by
  classical
  let inc : V→Finset E := fun z =>
    if h : ∃ u,e u=z then T.inc (Classical.choose h) else ∅
  have inc_at (a : U) : inc (e a)=T.inc a := by
    have h : ∃ u,e u=e a := ⟨a,rfl⟩
    simp only [inc,dif_pos h]
    rw [e.injective (Classical.choose_spec h)]
  refine ⟨inc,?_,T.D,T.D_nonneg,?_⟩
  · intro z f
    by_cases h : ∃ a,e a=z
    · obtain ⟨a,rfl⟩ := h
      rw [inc_at,T.exactInc]
      change _ ↔ e (N.head f)=e a ∨ e (N.tail f)=e a
      simp [e.injective.eq_iff]
    · have no : ¬ (e (N.head f)=z ∨ e (N.tail f)=z) := by
        rintro (he|he) <;> exact h ⟨_,he⟩
      simp [inc,h,liftNetwork,Function.comp_def,no]
  · intro z
    by_cases h : ∃ a,e a=z
    · obtain ⟨a,rfl⟩ := h
      rw [inc_at]
      exact T.bound a
    · simpa [inc,h] using T.D_nonneg

theorem lift_inc_at {N : Network U E} (T : BoundedIncidence N) (e : U ↪ V) (a : U) :
    (T.lift e).inc (e a)=T.inc a := by
  classical
  have h : ∃ u,e u=e a := ⟨a,rfl⟩
  simp only [BoundedIncidence.lift,dif_pos h]
  rw [e.injective (Classical.choose_spec h)]

theorem lift_other_at (N : Network U E) (e : U ↪ V) (a : U) (f : E) :
    other (liftNetwork e N) (e a) f = e (other N a f) := by
  unfold other
  change (if e (N.head f)=e a then e (N.tail f) else e (N.head f)) =
    e (if N.head f=a then N.tail f else N.head f)
  simp only [e.injective.eq_iff]
  split_ifs <;> rfl

theorem lift_nbr_at {N : Network U E} (T : BoundedIncidence N) (e : U ↪ V) (a : U) :
    (T.lift e).nbr (e a) = (T.nbr a).map e := by
  classical
  unfold BoundedIncidence.nbr
  rw [lift_inc_at]
  ext j
  constructor
  · intro hj
    obtain ⟨f,hf,he⟩ := Finset.mem_image.mp hj
    exact Finset.mem_map.mpr ⟨other N a f,Finset.mem_image.mpr ⟨f,hf,rfl⟩,
      (lift_other_at N e a f).symm.trans he⟩
  · intro hj
    obtain ⟨i,hi,he⟩ := Finset.mem_map.mp hj
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨f,hf,(lift_other_at N e a f).trans he⟩

theorem lift_c_at {N : Network U E} (T : BoundedIncidence N) (e : U ↪ V) (a z : U) :
    (T.lift e).c (e a) (e z) = T.c a z := by
  classical
  simp only [BoundedIncidence.c,lift_inc_at,lift_other_at,e.injective.eq_iff]
  rfl

end MakWindow
