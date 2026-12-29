import ASEPFiniteRangeAbsoluteArrowMark
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

def asepFiniteRangeCyclePlacements {ι:Type*} [Fintype ι] (v:ι↪Site) (e:ι≃ι) (V:Finset Site):Finset Site:=
  Finset.univ.biUnion fun i=> (insert 0 (actualPalmBulkAffectedSites V (v (e i)-v i))).image (fun x=>v i-x)

theorem asepFiniteRangeCyclePlacementVertex {ι:Type*} [Fintype ι] (v:ι↪Site) (e:ι≃ι) (V:Finset Site) (i:ι):
    v i∈asepFiniteRangeCyclePlacements v e V:=by
  apply Finset.mem_biUnion.mpr
  exact ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨0,Finset.mem_insert_self _ _,sub_zero _⟩⟩

theorem asepFiniteRangeCyclePlacementDirectionSum {ι:Type*} [Fintype ι]
    (v:ι↪Site) (e:ι≃ι) (hne:∀i,v i≠v (e i)) (V:Finset Site) (F:ActualPalmObservable)
    (hF:actualPalmObservableSupport V F) (i:ι) (η:Site→Bool):
    (∑b∈asepFiniteRangeCyclePlacements v e V,asepFiniteRangeAbsoluteArrowIncrement F b (v i) (v (e i)) η)=
      (∑x∈actualPalmBulkAffectedSites V (v (e i)-v i),(F (asepFiniteRangeArrowUpdate (v (e i)-v i,some x) η)-F η))+
        (F (asepFiniteRangeArrowUpdate (v (e i)-v i,none) η)-F η):=by
  let z:=v (e i)-v i
  let S:=actualPalmBulkAffectedSites V z
  let T:=(insert 0 S).image (fun x=>v i-x)
  have hT:T⊆asepFiniteRangeCyclePlacements v e V:=fun x hx=>Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩
  rw [←Finset.sum_subset hT]
  · unfold T
    rw [Finset.sum_image (fun x hx y hy h=>sub_right_inj.mp h)]
    have hIns:insert 0 (S.erase 0)=insert 0 S:=by ext x;by_cases h:x=0 <;> simp [h]
    rw [←hIns,Finset.sum_insert (by simp)]
    have hBulk:(∑x∈S,(F (asepFiniteRangeArrowUpdate (z,some x) η)-F η))=
        ∑x∈S.erase 0,(F (asepFiniteRangeArrowUpdate (z,some x) η)-F η):=by
      symm
      apply Finset.sum_subset (Finset.erase_subset _ _)
      intro x hx hn
      have he:x=0:=by by_contra h;exact hn (Finset.mem_erase.mpr ⟨h,hx⟩)
      subst x
      simp [asepFiniteRangeArrowUpdate,asepFiniteRangeArrowGate,actualPalmBulkGate]
    change _=(∑x∈S,(F (asepFiniteRangeArrowUpdate (z,some x) η)-F η))+(F (asepFiniteRangeArrowUpdate (z,none) η)-F η)
    rw [hBulk]
    have Htag:asepFiniteRangeAbsoluteArrowIncrement F (v i-0) (v i) (v (e i)) η=
        F (asepFiniteRangeArrowUpdate (z,none) η)-F η:=by
      rw [sub_zero,asepFiniteRangeAbsoluteArrowUpdateExact _ _ _ _ (hne i)]
      simp [asepFiniteRangeAbsoluteArrowMark,z]
    rw [Htag,add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    have h:x≠0:=(Finset.mem_erase.mp hx).1
    rw [asepFiniteRangeAbsoluteArrowUpdateExact _ _ _ _ (hne i)]
    unfold asepFiniteRangeAbsoluteArrowMark
    have he:v i-(v i-x)=x:=by abel
    rw [he,if_neg (fun H=>h (by rw [←he,←H,sub_self]))]
  · intro b hb hbt
    have hb1:v i≠b:=by
      intro H
      apply hbt
      exact Finset.mem_image.mpr ⟨0,Finset.mem_insert_self _ _,(sub_zero _).trans H⟩
    have hx:v i-b∉S:=by
      intro hx
      apply hbt
      exact Finset.mem_image.mpr ⟨v i-b,Finset.mem_insert_of_mem hx,by abel⟩
    exact asepFiniteRangeAbsoluteArrowIncrementOutside V F hF b _ _ (hne i) hb1 hx η

#print axioms asepFiniteRangeCyclePlacementVertex
#print axioms asepFiniteRangeCyclePlacementDirectionSum
end
end ASEPTwoPin
