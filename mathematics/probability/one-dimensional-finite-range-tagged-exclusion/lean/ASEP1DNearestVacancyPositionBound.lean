import ASEP1DVacancyPathWithin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem nearestVacancyLeft_positionBound (g:ℤ→ℕ) (i:ℤ) (h:0<g i) (j:ℤ):
    |gapPosition (transferVacancy g i (i-1)) j-gapPosition g j|≤2:=by
  let η:=gapDecode g
  have hη:=gapDecode_twoSided g
  have hv:=nearestOrderRightVacant η hη i (by simpa [η,gapSequence_decode] using h)
  have E:=nearestOrderPositions_update η hη i 1 (by norm_num) hv j
  have H:=pureNearestVacancyLeft g i h
  rw [←orderPosition_decode g i] at H
  have hd:=orderArrowShift_bound (palmOccupation η) (orderPosition η i) 1
  rw [←nearestMarkedOrderArrow_agreement η hη (orderPosition η i) 1 (by norm_num)] at E
  change orderArrowShift (palmOccupation η) (orderPosition η i) 1+orderPosition (markedArrowUpdate (orderPosition η i) 1 η) j=orderPosition η j+(if j=i then 1 else 0) at E
  change gapDecode (transferVacancy g i (i-1))=markedArrowUpdate (orderPosition η i) 1 η at H
  rw [←H,orderPosition_decode,show η=gapDecode g by rfl,orderPosition_decode,orderPosition_decode] at E
  unfold η at hd
  rw [orderPosition_decode] at hd
  let d:=orderArrowShift (palmOccupation (gapDecode g)) (gapPosition g i) 1
  have hD:|d|≤1:=by simpa [d] using hd
  have H:(gapPosition (transferVacancy g i (i-1)) j-gapPosition g j)=(if j=i then (1:ℤ) else 0)-d:=by unfold d;omega
  rw [H]
  apply (abs_sub _ _).trans
  have hA:|(if j=i then (1:ℤ) else 0)|≤1:=by split_ifs<;>norm_num
  omega
theorem nearestVacancyRight_positionBound (g:ℤ→ℕ) (i:ℤ) (h:0<g i) (j:ℤ):
    |gapPosition (transferVacancy g i (i+1)) j-gapPosition g j|≤2:=by
  let η:=gapDecode g
  have hη:=gapDecode_twoSided g
  have hv:=nearestOrderLeftVacant η hη (i+1) (by simpa [η,gapSequence_decode] using h)
  have hv':palmOccupation η (orderPosition η (i+1)+(-1))=false:=by simpa [sub_eq_add_neg] using hv
  have E:=nearestOrderPositions_update η hη (i+1) (-1) (by norm_num) hv' j
  have H:=pureNearestVacancyRight g i h
  rw [←orderPosition_decode g (i+1)] at H
  have hd:=orderArrowShift_bound (palmOccupation η) (orderPosition η (i+1)) (-1)
  rw [←nearestMarkedOrderArrow_agreement η hη (orderPosition η (i+1)) (-1) (by norm_num)] at E
  change gapDecode (transferVacancy g i (i+1))=markedArrowUpdate (orderPosition η (i+1)) (-1) η at H
  rw [←H,orderPosition_decode,show η=gapDecode g by rfl,orderPosition_decode,orderPosition_decode] at E
  unfold η at hd
  rw [orderPosition_decode] at hd
  let d:=orderArrowShift (palmOccupation (gapDecode g)) (gapPosition g (i+1)) (-1)
  have hD:|d|≤1:=by simpa [d] using hd
  have H:(gapPosition (transferVacancy g i (i+1)) j-gapPosition g j)=(if j=i+1 then (-1:ℤ) else 0)-d:=by unfold d;omega
  rw [H]
  apply (abs_sub _ _).trans
  have hA:|(if j=i+1 then (-1:ℤ) else 0)|≤1:=by split_ifs<;>norm_num
  omega
theorem nearestVacancyStep_positionBound {g h:ℤ→ℕ} (H:NearestVacancyStep g h) (j:ℤ):
    |gapPosition h j-gapPosition g j|≤2:=by
  obtain ⟨i,k,hd,hg,rfl⟩:=H
  have E:=nearestAbs_one (i-k) hd
  rcases E with E|E
  · have H:k=i-1:=by omega
    subst k;exact nearestVacancyLeft_positionBound g i hg j
  · have H:k=i+1:=by omega
    subst k;exact nearestVacancyRight_positionBound g i hg j
theorem nearestVacancyPathWithin_positionBound {lo hi:ℤ} {g h:ℤ→ℕ} {n:ℕ} (H:NearestVacancyPathWithin lo hi g h n) (j:ℤ):
    |gapPosition h j-gapPosition g j|≤2*(n:ℤ):=by
  induction H with
  | nil=>simp
  | @cons g h k n H1 H2 ih=>
    obtain ⟨i,l,_,_,_,_,hd,hpos,he⟩:=H1
    have E:=nearestVacancyStep_positionBound (g:=g) (h:=h) ⟨i,l,hd,hpos,he⟩ j
    have K:=abs_add_le (gapPosition k j-gapPosition h j) (gapPosition h j-gapPosition g j)
    rw [show gapPosition k j-gapPosition h j+(gapPosition h j-gapPosition g j)=gapPosition k j-gapPosition g j by ring] at K
    push_cast
    omega
#print axioms nearestVacancyLeft_positionBound
#print axioms nearestVacancyRight_positionBound
#print axioms nearestVacancyStep_positionBound
#print axioms nearestVacancyPathWithin_positionBound
end
end ASEP1D
