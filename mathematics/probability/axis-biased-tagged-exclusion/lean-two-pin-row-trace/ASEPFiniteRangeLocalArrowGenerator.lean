import ASEPFiniteRangeFiniteArrowGenerator
import ASEPActualPalmLocalArrowGenerator
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def asepFiniteRangeFiniteLocalGenerator (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (F:ActualPalmObservable):ActualPalmObservable:=
  fun η=>asepFiniteRangeFiniteArrowSum D p S F η-(asepFiniteRangeFiniteArrowRate D p S:ℂ)*F η

theorem asepFiniteRangeBulkArrowOutsideSupport (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (i:Site) (x:Site) (hx:x∉actualPalmBulkAffectedSites V i) (η:Site→Bool):
    F (asepFiniteRangeArrowUpdate (i,some x) η)-F η=0:=by
  unfold asepFiniteRangeArrowUpdate asepFiniteRangeArrowGate asepFiniteRangeArrowPermutation actualPalmBulkGate
  dsimp only
  by_cases h0:x=0∨x= -i
  · simp [h0]
  · simp only [if_neg h0]
    split_ifs with h
    · have hx0:x≠0:=fun he=>h0 (Or.inl he)
      have hx1:x+i≠0:=fun he=>h0 (Or.inr (eq_neg_of_add_eq_zero_left he))
      obtain ⟨ha,hb⟩:=actualPalmBulkOutsideAffected V _ x hx0 hx1 hx
      apply sub_eq_zero.mpr
      apply hF
      intro y hy
      simp [Equiv.swap_apply_of_ne_of_ne (show y≠squeezeSite x from fun he=>ha (he ▸ hy)) (show y≠squeezeSite (x+i) from fun he=>hb (he ▸ hy))]
    · simp

theorem asepFiniteRangeFiniteLocalGeneratorBranches (D:Finset Site) (p:Site→ℝ) (S:Site→Finset Site) (V:Finset Site)
    (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F):
    asepFiniteRangeFiniteLocalGenerator D p S F=
      fun η=>∑i∈D,(p i:ℂ)*
       ((∑x∈(S i∩actualPalmBulkAffectedSites V i),
         (asepFiniteRangeArrowBranch (i,some x) true F η-asepFiniteRangeArrowBranch (i,some x) false F η))+
        (asepFiniteRangeArrowBranch (i,none) true F η-asepFiniteRangeArrowBranch (i,none) false F η)):=by
  funext η
  unfold asepFiniteRangeFiniteLocalGenerator asepFiniteRangeFiniteArrowSum asepFiniteRangeFiniteArrowRate
  push_cast
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [←asepFiniteRangeArrowBranchDifference]
  have he:(∑x∈S i∩actualPalmBulkAffectedSites V i,
      (F (asepFiniteRangeArrowUpdate (i,some x) η)-F η))=
      ∑x∈S i,(F (asepFiniteRangeArrowUpdate (i,some x) η)-F η):=by
    apply Finset.sum_subset Finset.inter_subset_left
    intro x hx hn
    exact asepFiniteRangeBulkArrowOutsideSupport V F hF i x (fun hh=>hn (Finset.mem_inter.mpr ⟨hx,hh⟩)) η
  rw [he,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

#print axioms asepFiniteRangeBulkArrowOutsideSupport
#print axioms asepFiniteRangeFiniteLocalGeneratorBranches
end
end ASEPTwoPin
