import ASEPActualPalmLocalArrowBranches
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmFiniteLocalGenerator (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (F:ActualPalmObservable):ActualPalmObservable:=
  fun η=>actualPalmFiniteArrowSum p S F η-(actualPalmFiniteArrowRate p S:ℂ)*F η

theorem actualPalmBulkArrowOutsideSupport (V:Finset Site) (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F)
    (i:Fin 4) (x:Site) (hx:x∉actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))) (η:Site→Bool):
    F (actualPalmArrowUpdate (i,some x) η)-F η=0:=by
  unfold actualPalmArrowUpdate
  dsimp only
  split_ifs with h0 h
  · simp
  · have hx0:x≠0:=fun he=>h0 (Or.inl he)
    have hx1:x+actualPalmDirection (actualNearestTagKind i)≠0:=fun he=>h0 (Or.inr (eq_neg_of_add_eq_zero_left he))
    obtain ⟨ha,hb⟩:=actualPalmBulkOutsideAffected V _ x hx0 hx1 hx
    apply sub_eq_zero.mpr
    apply hF
    intro y hy
    simp [Equiv.swap_apply_of_ne_of_ne (show y≠squeezeSite x from fun he=>ha (he ▸ hy)) (show y≠squeezeSite (x+actualPalmDirection (actualNearestTagKind i)) from fun he=>hb (he ▸ hy))]
  · simp

theorem actualPalmBulkAffectedCardBound (V:Finset Site) (z:Site): (actualPalmBulkAffectedSites V z).card≤2*V.card:=by
  unfold actualPalmBulkAffectedSites
  apply (Finset.card_union_le _ _).trans
  rw [Finset.card_map]
  have h:=Finset.card_image_le (s:=V) (f:=unSqueezeSite)
  omega

theorem actualPalmFiniteLocalGeneratorBranches (p:Fin 4→ℝ) (S:Fin 4→Finset Site) (V:Finset Site)
    (F:ActualPalmObservable) (hF:actualPalmObservableSupport V F):
    actualPalmFiniteLocalGenerator p S F=
      fun η=>∑i:Fin 4,(p i:ℂ)*
       ((∑x∈(S i∩actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i))),
         (actualPalmArrowBranch (i,some x) true F η-actualPalmArrowBranch (i,some x) false F η))+
        (actualPalmArrowBranch (i,none) true F η-actualPalmArrowBranch (i,none) false F η)):=by
  funext η
  unfold actualPalmFiniteLocalGenerator actualPalmFiniteArrowSum actualPalmFiniteArrowRate
  push_cast
  rw [Finset.sum_mul,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [←actualPalmArrowBranchDifference]
  have he:(∑x∈S i∩actualPalmBulkAffectedSites V (actualPalmDirection (actualNearestTagKind i)),
      (F (actualPalmArrowUpdate (i,some x) η)-F η))=
      ∑x∈S i,(F (actualPalmArrowUpdate (i,some x) η)-F η):=by
    apply Finset.sum_subset Finset.inter_subset_left
    intro x hx hn
    exact actualPalmBulkArrowOutsideSupport V F hF i x (fun hh=>hn (Finset.mem_inter.mpr ⟨hx,hh⟩)) η
  rw [he,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  ring

#print axioms actualPalmBulkArrowOutsideSupport
#print axioms actualPalmBulkAffectedCardBound
#print axioms actualPalmFiniteLocalGeneratorBranches
end
end ASEPTwoPin
