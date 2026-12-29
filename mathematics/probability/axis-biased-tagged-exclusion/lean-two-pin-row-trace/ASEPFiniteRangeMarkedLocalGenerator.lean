import ASEPFiniteRangeMarkedArrowGenerator
import ASEPFiniteRangeLocalArrowGenerator
import ASEPActualPalmLocalArrowGenerator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeMarkedLocalGenerator (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ASEPFiniteRangeMarkedObservable D):ASEPFiniteRangeMarkedObservable D:=
  fun η=>asepFiniteRangeMarkedArrowSum D p S F η-(asepFiniteRangeFiniteArrowRate D p S:ℂ)*F η

theorem asepFiniteRangeMarkedBulkOutsideSupport (D V:Finset Site) (F:ASEPFiniteRangeMarkedObservable D) (hF:asepFiniteRangeMarkedSupport D V F)
    (i:Site) (x:Site) (hx:x∉actualPalmBulkAffectedSites V i) (η:ASEPFiniteRangeMarkedState D):
    F (asepFiniteRangeMarkedArrowUpdate D (i,some x) η)-F η=0:=by
  let G:ActualPalmObservable:=fun v=>F (v,η.2)
  have hG:actualPalmObservableSupport V G:=fun v w h=>hF v w η.2 h
  have he:asepFiniteRangeMarkedArrowUpdate D (i,some x) η=(asepFiniteRangeArrowUpdate (i,some x) η.1,η.2):=by
    apply Prod.ext
    · exact asepFiniteRangeMarkedArrowEnvironment _ _ _
    · unfold asepFiniteRangeMarkedArrowUpdate asepFiniteRangeMarkedMoved
      split_ifs <;> rfl
  rw [he]
  exact asepFiniteRangeBulkArrowOutsideSupport V G hG i x hx η.1

theorem asepFiniteRangeMarkedLocalGeneratorBranches (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (V:Finset Site)
    (F:ASEPFiniteRangeMarkedObservable D) (hF:asepFiniteRangeMarkedSupport D V F):
    asepFiniteRangeMarkedLocalGenerator D p S F=
      fun η=>∑i∈D,(p i:ℂ)*
       ((∑x∈(S i∩actualPalmBulkAffectedSites V i),
         (asepFiniteRangeMarkedBranch D (i,some x) true F η-asepFiniteRangeMarkedBranch D (i,some x) false F η))+
        (asepFiniteRangeMarkedBranch D (i,none) true F η-asepFiniteRangeMarkedBranch D (i,none) false F η)):=by
  funext η
  unfold asepFiniteRangeMarkedLocalGenerator asepFiniteRangeMarkedArrowSum asepFiniteRangeFiniteArrowRate
  push_cast
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [←asepFiniteRangeMarkedBranchDifference]
  have he:(∑x∈S i∩actualPalmBulkAffectedSites V i,
      (F (asepFiniteRangeMarkedArrowUpdate D (i,some x) η)-F η))=
      ∑x∈S i,(F (asepFiniteRangeMarkedArrowUpdate D (i,some x) η)-F η):=by
    apply Finset.sum_subset Finset.inter_subset_left
    intro x hx hn
    exact asepFiniteRangeMarkedBulkOutsideSupport D V F hF i x (fun hh=>hn (Finset.mem_inter.mpr ⟨hx,hh⟩)) η
  rw [he,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

#print axioms asepFiniteRangeMarkedBulkOutsideSupport
#print axioms asepFiniteRangeMarkedLocalGeneratorBranches
end
end ASEPTwoPin
