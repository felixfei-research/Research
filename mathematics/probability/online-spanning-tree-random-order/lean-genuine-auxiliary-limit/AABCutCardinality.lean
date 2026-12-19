import AABActualCompleteGraphCuts

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal NNReal BigOperators
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 1600000

theorem mem_cutEdges {n : ℕ} (U V : Finset (Fin n)) (e : CompleteEdge n) :
    e ∈ cutEdges U V ↔ (e.val.1 ∈ U ∧ e.val.2 ∈ V) ∨ (e.val.1 ∈ V ∧ e.val.2 ∈ U) := by
  simp [cutEdges]

def orderedCutEdge {n : ℕ} {U V : Finset (Fin n)} (hUV : Disjoint U V)
    (x : U × V) : {e // e ∈ cutEdges U V} := by
  have hne : x.1.val ≠ x.2.val := fun h => (Finset.disjoint_left.mp hUV) x.1.prop (h ▸ x.2.prop)
  by_cases h : x.1.val < x.2.val
  · exact ⟨⟨(x.1.val,x.2.val),h⟩,(mem_cutEdges ..).mpr (Or.inl ⟨x.1.prop,x.2.prop⟩)⟩
  · exact ⟨⟨(x.2.val,x.1.val),lt_of_le_of_ne (le_of_not_gt h) hne.symm⟩,
      (mem_cutEdges ..).mpr (Or.inr ⟨x.2.prop,x.1.prop⟩)⟩

def cutEdgeEquiv {n : ℕ} {U V : Finset (Fin n)} (hUV : Disjoint U V) :
    (U × V) ≃ {e // e ∈ cutEdges U V} :=
  Equiv.ofBijective (orderedCutEdge hUV) ⟨by
    intro x y hxy
    have hp : (orderedCutEdge hUV x).val.val = (orderedCutEdge hUV y).val.val :=
      congrArg (fun z => z.val.val) hxy
    unfold orderedCutEdge at hp
    by_cases hx : x.1.val < x.2.val <;> by_cases hy : y.1.val < y.2.val
    · simp only [dif_pos hx,dif_pos hy] at hp
      exact Prod.ext (Subtype.ext (congrArg Prod.fst hp)) (Subtype.ext (congrArg Prod.snd hp))
    · simp only [dif_pos hx,dif_neg hy] at hp
      have he : x.1.val = y.2.val := congrArg Prod.fst hp
      exact False.elim ((Finset.disjoint_left.mp hUV) x.1.prop (he.symm ▸ y.2.prop))
    · simp only [dif_neg hx,dif_pos hy] at hp
      have he : x.2.val = y.1.val := congrArg Prod.fst hp
      exact False.elim ((Finset.disjoint_left.mp hUV) y.1.prop (he ▸ x.2.prop))
    · simp only [dif_neg hx,dif_neg hy] at hp
      exact Prod.ext (Subtype.ext (congrArg Prod.snd hp)) (Subtype.ext (congrArg Prod.fst hp)),
    by
      rintro ⟨e,he⟩
      rcases (mem_cutEdges U V e).mp he with h | h
      · refine ⟨(⟨e.val.1,h.1⟩,⟨e.val.2,h.2⟩),?_⟩
        apply Subtype.ext
        apply Subtype.ext
        simp [orderedCutEdge,e.prop]
      · refine ⟨(⟨e.val.2,h.2⟩,⟨e.val.1,h.1⟩),?_⟩
        apply Subtype.ext
        apply Subtype.ext
        simp [orderedCutEdge,not_lt_of_ge e.prop.le]⟩

theorem cutEdges_cross_card {n : ℕ} {U V : Finset (Fin n)} (hUV : Disjoint U V) :
    (cutEdges U V).card = U.card*V.card := by
  have he := Fintype.card_congr (cutEdgeEquiv hUV)
  simpa using he.symm

def internalOrient {n : ℕ} (U : Finset (Fin n))
    (p : {e // e ∈ cutEdges U U} × Bool) : {z // z ∈ U.offDiag} := by
  have hMem := (mem_cutEdges U U p.1.val).mp p.1.prop
  have he : p.1.val.val.1 ∈ U ∧ p.1.val.val.2 ∈ U := hMem.elim id id
  by_cases b : p.2 = true
  · exact ⟨(p.1.val.val.1,p.1.val.val.2),Finset.mem_offDiag.mpr ⟨he.1,he.2,p.1.val.prop.ne⟩⟩
  · exact ⟨(p.1.val.val.2,p.1.val.val.1),Finset.mem_offDiag.mpr ⟨he.2,he.1,p.1.val.prop.ne'⟩⟩

def internalUnorient {n : ℕ} (U : Finset (Fin n)) (p : {z // z ∈ U.offDiag}) :
    {e // e ∈ cutEdges U U} × Bool := by
  have hh := Finset.mem_offDiag.mp p.prop
  have hx := hh.1
  have hy := hh.2.1
  have hne := hh.2.2
  by_cases ht : p.val.1 < p.val.2
  · exact (⟨⟨p.val,ht⟩,(mem_cutEdges ..).mpr (Or.inl ⟨hx,hy⟩)⟩,true)
  · exact (⟨⟨p.val.swap,lt_of_le_of_ne (le_of_not_gt ht) hne.symm⟩,
      (mem_cutEdges ..).mpr (Or.inl ⟨hy,hx⟩)⟩,false)

def internalOrientationEquiv {n : ℕ} (U : Finset (Fin n)) :
    ({e // e ∈ cutEdges U U} × Bool) ≃ {z // z ∈ U.offDiag} where
  toFun := internalOrient U
  invFun := internalUnorient U
  left_inv p := by
    rcases p with ⟨⟨⟨⟨a,b⟩,hab⟩,hm⟩,f⟩
    cases f <;> simp [internalOrient,internalUnorient,hab,not_lt_of_ge hab.le]
  right_inv p := by
    rcases p with ⟨⟨a,b⟩,hm⟩
    by_cases he : a < b <;> simp [internalOrient,internalUnorient,he]

theorem cutEdges_internal_double_card {n : ℕ} (U : Finset (Fin n)) :
    2*(cutEdges U U).card = U.card*U.card - U.card := by
  have h := Fintype.card_congr (internalOrientationEquiv U)
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Fintype.card_coe,Finset.offDiag_card] at h
  simpa only [mul_comm] using h

#print axioms cutEdges_internal_double_card
#print axioms cutEdges_cross_card
end AABFluid
