import ASEPFiniteRangeBoundedFiniteSemigroup
import ASEPActualPalmFiniteArrowSupport
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeArrowUpdateSupport (V:Finset Site) (a:ASEPFiniteRangeArrowMark):Finset Site:=
  V∪(asepFiniteRangeArrowBranchSupport V a true∪asepFiniteRangeArrowBranchSupport V a false)

theorem asepFiniteRangeArrowUpdateSupportCorrect (V:Finset Site) (a:ASEPFiniteRangeArrowMark) (F:ActualPalmObservable)
    (hF:actualPalmObservableSupport V F):
    actualPalmObservableSupport (asepFiniteRangeArrowUpdateSupport V a) (F∘asepFiniteRangeArrowUpdate a):=by
  intro η ξ h
  have hV:=hF η ξ (fun x hx=>h x (Finset.mem_union_left _ hx))
  have hT:=asepFiniteRangeArrowBranchSupportCorrect V a F hF true η ξ (fun x hx=>h x (Finset.mem_union_right _ (Finset.mem_union_left _ hx)))
  have hU:=asepFiniteRangeArrowBranchSupportCorrect V a F hF false η ξ (fun x hx=>h x (Finset.mem_union_right _ (Finset.mem_union_right _ hx)))
  change F (asepFiniteRangeArrowUpdate a η)=F (asepFiniteRangeArrowUpdate a ξ)
  have he:=asepFiniteRangeArrowBranchDifference a F η
  rw [hV,hT,hU,←asepFiniteRangeArrowBranchDifference a F ξ] at he
  simpa only [sub_add_cancel] using congrArg (fun z:ℂ=>z+F ξ) he

def asepFiniteRangeFiniteArrowSupport (D:Finset Site) (S:Site→Finset Site) (V:Finset Site):Finset Site:=
  D.biUnion (fun i=>
     ((S i).biUnion fun x=>asepFiniteRangeArrowUpdateSupport V (i,some x))∪asepFiniteRangeArrowUpdateSupport V (i,none))

theorem asepFiniteRangeFiniteArrowSumSupport (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (V:Finset Site) (F:ActualPalmObservable)
    (hF:actualPalmObservableSupport V F):
    actualPalmObservableSupport (asepFiniteRangeFiniteArrowSupport D S V) (asepFiniteRangeFiniteArrowSum D p S F):=by
  intro η ξ h
  unfold asepFiniteRangeFiniteArrowSum
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  have hb:∀x∈S i,F (asepFiniteRangeArrowUpdate (i,some x) η)=F (asepFiniteRangeArrowUpdate (i,some x) ξ):=by
    intro x hx
    apply asepFiniteRangeArrowUpdateSupportCorrect V (i,some x) F hF η ξ
    intro y hy
    apply h
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨x,hx,hy⟩)⟩
  have ht:F (asepFiniteRangeArrowUpdate (i,none) η)=F (asepFiniteRangeArrowUpdate (i,none) ξ):=by
    apply asepFiniteRangeArrowUpdateSupportCorrect V (i,none) F hF η ξ
    intro y hy
    exact h y (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_union_right _ hy⟩)
  rw [Finset.sum_congr rfl hb,ht]

#print axioms asepFiniteRangeArrowUpdateSupportCorrect
#print axioms asepFiniteRangeFiniteArrowSumSupport
end
end ASEPTwoPin
