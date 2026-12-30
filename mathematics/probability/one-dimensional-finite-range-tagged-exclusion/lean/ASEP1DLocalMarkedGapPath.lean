import ASEP1DNearestVacancyPositionBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def LocalMarkedGapStep (B:ℤ) (g h:ℤ→ℕ):Prop:=
  ∃u z:ℤ, |u|≤B ∧ 0 < |z| ∧ |z|≤2 ∧ palmOccupation (gapDecode g) u=true∧palmOccupation (gapDecode g) (u+z)=false∧
    gapDecode h=markedArrowUpdate u z (gapDecode g)
inductive LocalMarkedGapPath (B:ℤ) : (ℤ→ℕ)→(ℤ→ℕ)→ℕ→Prop
  | nil (g:ℤ→ℕ):LocalMarkedGapPath B g g 0
  | cons {g h k:ℤ→ℕ} {n:ℕ}:LocalMarkedGapStep B g h→LocalMarkedGapPath B h k n→LocalMarkedGapPath B g k (n+1)
theorem localMarkedGapPath_widen {B C:ℤ} {g h:ℤ→ℕ} {n:ℕ} (H:LocalMarkedGapPath B g h n) (hBC:B≤C):LocalMarkedGapPath C g h n:=by
  induction H with
  | nil=>exact LocalMarkedGapPath.nil _
  | cons he hp ih=>
    obtain ⟨u,z,hu,hz,hz2,h1,h2,h3⟩:=he
    exact LocalMarkedGapPath.cons ⟨u,z,hu.trans hBC,hz,hz2,h1,h2,h3⟩ ih
theorem localMarkedGapPath_append {B:ℤ} {g h k:ℤ→ℕ} {n m:ℕ} (H:LocalMarkedGapPath B g h n) (J:LocalMarkedGapPath B h k m):LocalMarkedGapPath B g k (n+m):=by
  induction H with
  | nil=>simpa using J
  | @cons g h l n he hp ih=>
    rw [show n+1+m=n+m+1 by omega]
    exact LocalMarkedGapPath.cons he (ih J)
theorem nearestVacancyStepWithin_local {lo hi B:ℤ} {g h:ℤ→ℕ} (H:NearestVacancyStepWithin lo hi g h)
    (hB:∀j,lo≤j→j≤hi→|gapPosition g j|≤B):
    LocalMarkedGapStep B g h:=by
  obtain ⟨i,k,hi0,hi1,hk0,hk1,hd,hpos,rfl⟩:=H
  have hd':i-k=1∨i-k= -1:=nearestAbs_one _ hd
  have hη:=gapDecode_twoSided g
  rcases hd' with hd'|hd'
  · have E:k=i-1:=by omega
    subst k
    refine ⟨gapPosition g i,1,hB i hi0 hi1,by norm_num,by norm_num,(gapDecode_palm_iff g _).mpr ⟨i,rfl⟩,?_,pureNearestVacancyLeft g i hpos⟩
    rw [←orderPosition_decode g i]
    exact nearestOrderRightVacant _ hη _ (by simpa [gapSequence_decode] using hpos)
  · have E:k=i+1:=by omega
    subst k
    refine ⟨gapPosition g (i+1),-1,hB (i+1) hk0 hk1,by norm_num,by norm_num,(gapDecode_palm_iff g _).mpr ⟨i+1,rfl⟩,?_,pureNearestVacancyRight g i hpos⟩
    rw [←orderPosition_decode g (i+1)]
    exact nearestOrderLeftVacant _ hη _ (by simpa [gapSequence_decode] using hpos)
theorem nearestVacancyPathWithin_local {lo hi B:ℤ} {g h:ℤ→ℕ} {n:ℕ} (H:NearestVacancyPathWithin lo hi g h n)
    (hB:∀j,lo≤j→j≤hi→|gapPosition g j|≤B):
    LocalMarkedGapPath (B+2*(n:ℤ)) g h n:=by
  induction H generalizing B with
  | nil=>simp only [Nat.cast_zero,mul_zero,add_zero];exact LocalMarkedGapPath.nil _
  | @cons g h k n H1 H2 ih=>
    have He:=nearestVacancyStepWithin_local H1 hB
    obtain ⟨i,l,hi0,hi1,hl0,hl1,hd,hpos,hH⟩:=H1
    have hBh:∀j,lo≤j→j≤hi→|gapPosition h j|≤B+2:=by
      intro j hj0 hj1
      have H:=nearestVacancyStep_positionBound (g:=g) (h:=h) ⟨i,l,hd,hpos,hH⟩ j
      have E:=abs_add_le (gapPosition h j-gapPosition g j) (gapPosition g j)
      rw [sub_add_cancel] at E
      exact E.trans (by linarith [hB j hj0 hj1])
    have Hh:=ih hBh
    have HE:B+2*((n+1:ℕ):ℤ)=B+2+2*(n:ℤ):=by push_cast;ring
    rw [HE]
    apply LocalMarkedGapPath.cons _ Hh
    obtain ⟨u,z,hu,hz,hz2,h1,h2,h3⟩:=He
    exact ⟨u,z,by omega,hz,hz2,h1,h2,h3⟩
#print axioms localMarkedGapPath_widen
#print axioms localMarkedGapPath_append
#print axioms nearestVacancyStepWithin_local
#print axioms nearestVacancyPathWithin_local
end
end ASEP1D
