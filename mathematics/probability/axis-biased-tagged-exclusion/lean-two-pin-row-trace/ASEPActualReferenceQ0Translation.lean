import ASEPActualReferenceBallisticScalar
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

def actualReferenceEdgeShift (p:Fin 2→ℤ) (e:Site×Site):Site×Site:=(jointShiftSite p e.1,jointShiftSite p e.2)

def actualReferenceEdgeShiftEquiv (p:Fin 2→ℤ):(Site×Site)≃(Site×Site) where
  toFun:=actualReferenceEdgeShift p
  invFun:=actualReferenceEdgeShift (-p)
  left_inv e:=by apply Prod.ext <;> simp [actualReferenceEdgeShift,jointShiftSite_add,jointShiftSite_zero]
  right_inv e:=by apply Prod.ext <;> simp [actualReferenceEdgeShift,jointShiftSite_add,jointShiftSite_zero]

theorem actualReferenceActiveEdges_shift (p:Fin 2→ℤ) (B:Finset Site):
    (actualReferenceActiveEdges B).map (actualReferenceEdgeShiftEquiv p).toEmbedding=
      actualReferenceActiveEdges (jointShiftCloud p B):=by
  classical
  have hmem:∀x:Site,jointShiftSite p x∈jointShiftCloud p B↔x∈B:=by
    intro x
    rw [jointShiftCloud_mem]
    constructor
    · rintro ⟨y,hy,he⟩
      exact (jointShiftSite_inj p he) ▸ hy
    · intro hx;exact ⟨x,hx,rfl⟩
  ext e
  rw [Finset.mem_map,actualReferenceActiveEdges_mem]
  constructor
  · rintro ⟨a,ha,rfl⟩
    change neighbor (jointShiftSite p a.1) (jointShiftSite p a.2) ∧
      ¬(jointShiftSite p a.1∈jointShiftCloud p B↔jointShiftSite p a.2∈jointShiftCloud p B)
    rw [neighbor_jointShift,hmem,hmem]
    exact (actualReferenceActiveEdges_mem B a).mp ha
  · intro he
    let a:=(actualReferenceEdgeShiftEquiv p).symm e
    have h:(actualReferenceEdgeShiftEquiv p) a=e:=(actualReferenceEdgeShiftEquiv p).apply_symm_apply e
    refine ⟨a,?_,h⟩
    rw [←h] at he
    change neighbor (jointShiftSite p a.1) (jointShiftSite p a.2) ∧
      ¬(jointShiftSite p a.1∈jointShiftCloud p B↔jointShiftSite p a.2∈jointShiftCloud p B) at he
    rw [neighbor_jointShift,hmem,hmem] at he
    exact (actualReferenceActiveEdges_mem B a).mpr he

theorem actualReferenceQ0_translation (n:ℕ) (p:Fin 2→ℤ) (f:Finset Site→ℂ) (B:Finset Site):
    actualReferenceQ0 n f (jointShiftCloud p B)=actualReferenceQ0 n (fun A=>f (jointShiftCloud p A)) B:=by
  classical
  unfold actualReferenceQ0
  rw [jointShiftCloud_card]
  split_ifs
  · rw [←actualReferenceActiveEdges_shift p B,Finset.sum_map]
    apply Finset.sum_congr rfl;intro e he
    change f (jointShiftCloud p B)-f (swapSet (jointShiftSite p e.1) (jointShiftSite p e.2) (jointShiftCloud p B))=_
    rw [←jointShiftCloud_swap]
  · rfl

#print axioms actualReferenceQ0_translation
end
end ASEPTwoPin
