import ASEP1DPureGapNearestStep
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def NearestVacancyStep (g h:ℤ→ℕ):Prop:=
  ∃i k:ℤ,|i-k|=1∧0<g i∧h=transferVacancy g i k
inductive NearestVacancyPath : (ℤ→ℕ)→(ℤ→ℕ)→ℕ→Prop
  | nil (g:ℤ→ℕ):NearestVacancyPath g g 0
  | cons {g h k:ℤ→ℕ} {n:ℕ}:NearestVacancyStep g h→NearestVacancyPath h k n→NearestVacancyPath g k (n+1)
theorem nearestVacancyStep_reverse (g h:ℤ→ℕ) (H:NearestVacancyStep g h):NearestVacancyStep h g:=by
  obtain ⟨i,k,hd,hpos,rfl⟩:=H
  have hn:i≠k:=by intro E;rw [E,sub_self,abs_zero] at hd;omega
  refine ⟨k,i,?_,?_,(transferVacancy_inverse g i k hn hpos).symm⟩
  · rw [abs_sub_comm];exact hd
  · rw [transferVacancy_target _ _ _ hn];omega
theorem nearestVacancyPath_append {g h k:ℤ→ℕ} {n m:ℕ} (H:NearestVacancyPath g h n) (J:NearestVacancyPath h k m):
    NearestVacancyPath g k (n+m):=by
  induction H with
  | nil=>simpa using J
  | @cons g h l n hstep hpath ih=>
    have K:=NearestVacancyPath.cons hstep (ih J)
    rw [show n+1+m=n+m+1 by omega]
    exact K
theorem nearestVacancyPath_reverse {g h:ℤ→ℕ} {n:ℕ} (H:NearestVacancyPath g h n):
    NearestVacancyPath h g n:=by
  induction H with
  | nil=>exact NearestVacancyPath.nil _
  | @cons g h k n H1 H2 ih=>
    exact nearestVacancyPath_append ih (NearestVacancyPath.cons (nearestVacancyStep_reverse _ _ H1) (NearestVacancyPath.nil _))
theorem transferVacancy_gapShift (g:ℤ→ℕ) (i j k:ℤ):
    gapShift k (transferVacancy g i j)=transferVacancy (gapShift k g) (i-k) (j-k):=by
  ext l
  unfold gapShift transferVacancy
  simp_rw [show k+l=i↔l=i-k by omega,show k+l=j↔l=j-k by omega]
theorem nearestVacancyStep_shift {g h:ℤ→ℕ} (H:NearestVacancyStep g h) (k:ℤ):
    NearestVacancyStep (gapShift k g) (gapShift k h):=by
  obtain ⟨i,j,hd,hpos,rfl⟩:=H
  refine ⟨i-k,j-k,?_,?_,transferVacancy_gapShift g i j k⟩
  · rwa [show i-k-(j-k)=i-j by omega]
  · change 0<g (k+(i-k))
    rwa [show k+(i-k)=i by omega]
theorem nearestVacancyPath_shift {g h:ℤ→ℕ} {n:ℕ} (H:NearestVacancyPath g h n) (k:ℤ):
    NearestVacancyPath (gapShift k g) (gapShift k h) n:=by
  induction H with
  | nil=>exact NearestVacancyPath.nil _
  | cons he hp ih=>exact NearestVacancyPath.cons (nearestVacancyStep_shift he k) ih
theorem nearestVacancyStep_physical {g h:ℤ→ℕ} (H:NearestVacancyStep g h):
    ∃u z:ℤ,|z|=1∧palmOccupation (gapDecode g) u=true∧palmOccupation (gapDecode g) (u+z)=false∧
      gapDecode h=markedArrowUpdate u z (gapDecode g):=by
  obtain ⟨i,k,hd,hpos,rfl⟩:=H
  have hd':i-k=1∨i-k= -1:=nearestAbs_one _ hd
  have hη:=gapDecode_twoSided g
  rcases hd' with hd'|hd'
  · have E:k=i-1:=by omega
    subst k
    refine ⟨gapPosition g i,1,by norm_num,(gapDecode_palm_iff g _).mpr ⟨i,rfl⟩,?_,pureNearestVacancyLeft g i hpos⟩
    rw [←orderPosition_decode g i]
    exact nearestOrderRightVacant _ hη _ (by simpa [gapSequence_decode] using hpos)
  · have E:k=i+1:=by omega
    subst k
    refine ⟨gapPosition g (i+1),-1,by norm_num,(gapDecode_palm_iff g _).mpr ⟨i+1,rfl⟩,?_,pureNearestVacancyRight g i hpos⟩
    rw [←orderPosition_decode g (i+1)]
    exact nearestOrderLeftVacant _ hη _ (by simpa [gapSequence_decode] using hpos)
#print axioms nearestVacancyStep_reverse
#print axioms nearestVacancyPath_append
#print axioms nearestVacancyPath_reverse
#print axioms transferVacancy_gapShift
#print axioms nearestVacancyStep_shift
#print axioms nearestVacancyPath_shift
#print axioms nearestVacancyStep_physical
end
end ASEP1D
