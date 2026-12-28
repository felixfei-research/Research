import ASEPActualPalmBoundedObservableOperator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmArrowUpdateSupport (V:Finset Site) (a:ActualPalmArrowMark):Finset Site:=
  V∪(actualPalmArrowBranchSupport V a true∪actualPalmArrowBranchSupport V a false)

theorem actualPalmArrowUpdateSupportCorrect (V:Finset Site) (a:ActualPalmArrowMark) (F:ActualPalmObservable)
    (hF:actualPalmObservableSupport V F):
    actualPalmObservableSupport (actualPalmArrowUpdateSupport V a) (F∘actualPalmArrowUpdate a):=by
  intro η ξ h
  have hV:=hF η ξ (fun x hx=>h x (Finset.mem_union_left _ hx))
  have hT:=actualPalmArrowBranchSupportCorrect V a F hF true η ξ (fun x hx=>h x (Finset.mem_union_right _ (Finset.mem_union_left _ hx)))
  have hU:=actualPalmArrowBranchSupportCorrect V a F hF false η ξ (fun x hx=>h x (Finset.mem_union_right _ (Finset.mem_union_right _ hx)))
  change F (actualPalmArrowUpdate a η)=F (actualPalmArrowUpdate a ξ)
  have he:=actualPalmArrowBranchDifference a F η
  rw [hV,hT,hU,←actualPalmArrowBranchDifference a F ξ] at he
  simpa only [sub_add_cancel] using congrArg (fun z:ℂ=>z+F ξ) he

def actualPalmFiniteArrowSupport (S:Fin 4→Finset Site) (V:Finset Site):Finset Site:=
  (Finset.univ:Finset (Fin 4)).biUnion (fun i=>
     ((S i).biUnion fun x=>actualPalmArrowUpdateSupport V (i,some x))∪actualPalmArrowUpdateSupport V (i,none))

theorem actualPalmFiniteArrowSumSupport (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (V:Finset Site) (F:ActualPalmObservable)
    (hF:actualPalmObservableSupport V F):
    actualPalmObservableSupport (actualPalmFiniteArrowSupport S V) (actualPalmFiniteArrowSum p S F):=by
  intro η ξ h
  unfold actualPalmFiniteArrowSum
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have hb:∀x∈S i,F (actualPalmArrowUpdate (i,some x) η)=F (actualPalmArrowUpdate (i,some x) ξ):=by
    intro x hx
    apply actualPalmArrowUpdateSupportCorrect V (i,some x) F hF η ξ
    intro y hy
    apply h
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x,hx,hy⟩)⟩
  have ht:F (actualPalmArrowUpdate (i,none) η)=F (actualPalmArrowUpdate (i,none) ξ):=by
    apply actualPalmArrowUpdateSupportCorrect V (i,none) F hF η ξ
    intro y hy
    exact h y (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_union_right _ hy⟩)
  rw [Finset.sum_congr rfl hb,ht]

#print axioms actualPalmArrowUpdateSupportCorrect
#print axioms actualPalmFiniteArrowSumSupport
end
end ASEPTwoPin
