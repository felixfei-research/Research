import MakRealSlots
open Set Filter Finset MeasureTheory
namespace MakWindow
variable {I E Ω : Type*} [DecidableEq I] [DecidableEq E]

noncomputable def imageSubsetEquiv (A : Finset I) (f : I ↪ E) :
    {i // i∈A} ≃ {e // e∈A.map f} :=
  Equiv.ofBijective (fun i => ⟨f i.val,Finset.mem_map.mpr ⟨i.val,i.property,rfl⟩⟩) <| by
    constructor
    · intro i j h
      exact Subtype.ext (f.injective (congrArg Subtype.val h))
    · intro e
      obtain ⟨i,hi,he⟩ := Finset.mem_map.mp e.property
      exact ⟨⟨i,hi⟩,Subtype.ext he⟩

theorem inclusion_reindex (A : Finset I) (f : I↪E) (mark : Ω→E→Bool) (ω : Ω) :
    includes (fun ω i => mark ω (f i)) A ω ↔ includes mark (A.map f) ω := by
  constructor
  · intro h e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp he
    exact h i hi
  · intro h i hi
    exact h (f i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩)

theorem minor_reindex (A : Finset I) (f : I↪E) (K : E→E→ℝ) :
    minor A (fun i j => K (f i) (f j)) = minor (A.map f) K :=
  Matrix.det_submatrix_equiv_self (imageSubsetEquiv A f)
    (fun i j : {e // e∈A.map f} => K i.val j.val)

theorem minor_censor_sign_reindex (A : Finset I) (f : I↪E) (K : E→E→ℝ)
    (s : I→ℝ) (hs : ∀ i,s i*s i=1) :
    minor A (fun i j => s i*K (f i) (f j)*s j) = minor (A.map f) K := by
  rw [←minor_reindex A f K]
  exact determinant_sign_conjugation (fun i j : {i // i∈A} => K (f i.val) (f j.val))
    (fun i => s i.val) (fun i => hs i.val)

theorem HasConditionalTransfer.fixed_reindex {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (mark : Ω→E→Bool) (K : Ω→E→E→ℝ) (env : MeasurableSpace Ω)
    (h : @HasConditionalTransfer E _ Ω mΩ μ mark K env) (f : I↪E) :
    @HasConditionalTransfer I _ Ω mΩ μ (fun ω i => mark ω (f i))
      (fun ω i j => K ω (f i) (f j)) env := by
  intro A F hF hB
  simp_rw [inclusion_reindex A f mark,fun ω => minor_reindex A f (K ω)]
  exact h _ _ hF hB
end MakWindow
