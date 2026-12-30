import ASEP1DLocalMarkedGapPath
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem nearestVacancyStepWithin_local_open {lo hi B:ℤ} {g h:ℤ→ℕ} (H:NearestVacancyStepWithin lo hi g h)
    (hB:∀j,lo<j→j≤hi→|gapPosition g j|≤B):
    LocalMarkedGapStep B g h:=by
  obtain ⟨i,k,hi0,hi1,hk0,hk1,hd,hpos,rfl⟩:=H
  have hd':i-k=1∨i-k= -1:=nearestAbs_one _ hd
  have hη:=gapDecode_twoSided g
  rcases hd' with hd'|hd'
  · have E:k=i-1:=by omega
    subst k
    refine ⟨gapPosition g i,1,hB i (by omega) hi1,by norm_num,by norm_num,(gapDecode_palm_iff g _).mpr ⟨i,rfl⟩,?_,pureNearestVacancyLeft g i hpos⟩
    rw [←orderPosition_decode g i]
    exact nearestOrderRightVacant _ hη _ (by simpa [gapSequence_decode] using hpos)
  · have E:k=i+1:=by omega
    subst k
    refine ⟨gapPosition g (i+1),-1,hB (i+1) (by omega) hk1,by norm_num,by norm_num,(gapDecode_palm_iff g _).mpr ⟨i+1,rfl⟩,?_,pureNearestVacancyRight g i hpos⟩
    rw [←orderPosition_decode g (i+1)]
    exact nearestOrderLeftVacant _ hη _ (by simpa [gapSequence_decode] using hpos)
theorem nearestVacancyPathWithin_local_open {lo hi B:ℤ} {g h:ℤ→ℕ} {n:ℕ} (H:NearestVacancyPathWithin lo hi g h n)
    (hB:∀j,lo<j→j≤hi→|gapPosition g j|≤B):
    LocalMarkedGapPath (B+2*(n:ℤ)) g h n:=by
  induction H generalizing B with
  | nil=>simp only [Nat.cast_zero,mul_zero,add_zero];exact LocalMarkedGapPath.nil _
  | @cons g h k n H1 H2 ih=>
    have He:=nearestVacancyStepWithin_local_open H1 hB
    obtain ⟨i,l,hi0,hi1,hl0,hl1,hd,hpos,hH⟩:=H1
    have hBh:∀j,lo<j→j≤hi→|gapPosition h j|≤B+2:=by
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
#print axioms nearestVacancyStepWithin_local_open
#print axioms nearestVacancyPathWithin_local_open
end
end ASEP1D
