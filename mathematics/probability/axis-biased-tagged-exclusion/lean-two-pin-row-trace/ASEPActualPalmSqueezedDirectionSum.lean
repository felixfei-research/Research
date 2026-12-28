import ASEPActualPalmDirectionBondReindex
open Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
open Classical

def actualPalmNearestDirection (i:Fin 4):Site:=actualPalmDirection (actualNearestTagKind i)

theorem actualPalmNearestDirectionAt (x:Site) (i:Fin 4):x+actualPalmNearestDirection i=neighborAt x i:=by
  fin_cases i <;> rcases x with ⟨x,y⟩ <;>
    simp [actualPalmNearestDirection,actualPalmDirection,actualNearestTagKind,neighborAt,sub_eq_add_neg]

theorem actualPalmNearestDirectionInjective:Function.Injective actualPalmNearestDirection:=by
  change ∀i j:Fin 4,actualPalmNearestDirection i=actualPalmNearestDirection j→i=j
  decide

theorem actualPalmNearestDirectionNeighbor (x:Site) (i:Fin 4):neighbor x (x+actualPalmNearestDirection i):=by
  rcases x with ⟨x,y⟩
  fin_cases i <;> simp [actualPalmNearestDirection,actualPalmDirection,actualNearestTagKind,neighbor,Prod.fst_add,Prod.snd_add] <;> omega

def actualPalmValidDirections (a:Site):Finset (Fin 4):=
  Finset.univ.filter fun i=>unSqueezeSite a+actualPalmNearestDirection i≠0

def actualPalmSqueezedTarget (a:Site) (i:Fin 4):Site:=squeezeSite (unSqueezeSite a+actualPalmNearestDirection i)

theorem actualPalmSqueezedTargetNeighbor (a:Site) (i:Fin 4) (hi:i∈actualPalmValidDirections a):
    squeezedNeighbor a (actualPalmSqueezedTarget a i):=by
  unfold squeezedNeighbor actualPalmSqueezedTarget
  rw [unSqueeze_squeeze _ (Finset.mem_filter.mp hi).2]
  exact actualPalmNearestDirectionNeighbor _ _

theorem actualPalmSqueezedNeighborMem (a b:Site) (hb:squeezedNeighbor a b):
    b∈(actualPalmValidDirections a).image (actualPalmSqueezedTarget a):=by
  obtain ⟨i,_,hi⟩:=Finset.mem_image.mp (neighbor_mem (unSqueezeSite a) (unSqueezeSite b) hb)
  rw [←actualPalmNearestDirectionAt] at hi
  have hvalid:i∈actualPalmValidDirections a:=by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by rw [hi];exact unSqueezeSite_nonzero b⟩
  exact Finset.mem_image.mpr ⟨i,hvalid,by simp [actualPalmSqueezedTarget,hi,squeeze_unSqueeze]⟩

theorem actualPalmSqueezedTargetInj (a:Site):
    Set.InjOn (actualPalmSqueezedTarget a) (↑(actualPalmValidDirections a):Set (Fin 4)):=by
  intro i hi j hj h
  have h1:unSqueezeSite a+actualPalmNearestDirection i≠0:=(Finset.mem_filter.mp hi).2
  have h2:unSqueezeSite a+actualPalmNearestDirection j≠0:=(Finset.mem_filter.mp hj).2
  have hp:=congrArg unSqueezeSite h
  unfold actualPalmSqueezedTarget at hp
  rw [unSqueeze_squeeze _ h1,unSqueeze_squeeze _ h2] at hp
  exact actualPalmNearestDirectionInjective (add_left_cancel hp)

theorem actualPalmSqueezedRateDirection (rx ry:ℝ≥0∞) (a:Site) (i:Fin 4) (hi:i∈actualPalmValidDirections a):
    actualNearestSymmetricRate rx ry a (actualPalmSqueezedTarget a i)=if i=0∨i=1 then rx else ry:=by
  unfold actualNearestSymmetricRate actualPalmSqueezedTarget
  rw [unSqueeze_squeeze _ (Finset.mem_filter.mp hi).2]
  fin_cases i <;> simp [actualPalmNearestDirection,actualPalmDirection,actualNearestTagKind,Prod.fst_add] <;> omega

theorem actualPalmSqueezedRowDirectionSum (rx ry:ℝ≥0∞) (g:Finset Site→ℂ) (a:Site):
    (∑'b:Site,if squeezedNeighbor a b then actualNearestSymmetricRate rx ry a b*(∑'n:ℕ,actualBondEnergy n g a b) else 0)=
      ∑i:Fin 4,(if i=0∨i=1 then rx else ry)*(if unSqueezeSite a+actualPalmNearestDirection i=0 then 0 else
        ∑'n:ℕ,actualBondEnergy n g a (actualPalmSqueezedTarget a i)):=by
  let U:=(actualPalmValidDirections a).image (actualPalmSqueezedTarget a)
  rw [tsum_eq_sum (s:=U) (fun b hb=>by have h:¬squeezedNeighbor a b:=fun h=>hb (actualPalmSqueezedNeighborMem a b h);simp [h])]
  unfold U
  rw [Finset.sum_image (actualPalmSqueezedTargetInj a)]
  unfold actualPalmValidDirections
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:unSqueezeSite a+actualPalmNearestDirection i=0
  · simp [hi]
  · have hvalid:i∈actualPalmValidDirections a:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    simp [hi,actualPalmSqueezedTargetNeighbor a i hvalid,actualPalmSqueezedRateDirection rx ry a i hvalid]

#print axioms actualPalmNearestDirectionInjective
#print axioms actualPalmSqueezedRowDirectionSum
end
end ASEPTwoPin
