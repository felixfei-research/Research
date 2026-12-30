import ASEP1DLocalGapSwap
import ASEP1DVacancyActivationWithin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem gapPosition_shift (g:ℤ→ℕ) (q j:ℤ):
    gapPosition (gapShift q g) j=gapPosition g (q+j)-gapPosition g q:=by
  let η:=gapDecode g
  have hη:=gapDecode_twoSided g
  have he:gapSequence (orderReroot η q)=gapShift q g:=by
    ext i;rw [gapSequence_reroot η q i hη.1 hη.2];unfold η;rw [gapSequence_decode];rfl
  rw [←he,gapPosition_encode,orderPosition_reroot η q j hη.1 hη.2]
  unfold η
  rw [orderPosition_decode,orderPosition_decode]
theorem gapVacancyPositive_centerPosition (g:ℤ→ℕ) (hc:0<gapVacancyWeight g):gapPosition g 1=1:=by
  have hg:g 0=0:=by by_contra! H;simp [gapVacancyWeight,H] at hc
  have H:=gapPosition_step g 0
  rw [gapPosition_zero,show (0:ℤ)+1=1 by norm_num,sub_zero,hg] at H
  exact H
theorem localGapAnchorSwap_path (g:ℤ→ℕ) (k B:ℤ) (hB:0≤B) (hk:0<g k)
    (hpos:∀j,min k 0≤j→j≤max k 1→|gapPosition g j|≤B):
    ∃n,LocalMarkedGapPath (B+4*((g 0+k.natAbs:ℕ):ℤ)+2) g (gapShift 1 g) n∧n≤2*(g 0+k.natAbs)+3:=by
  obtain ⟨h,n,H,hc,hn⟩:=vacancyActivation_pathWithin g k hk
  have H1:=nearestVacancyPathWithin_local H hpos
  have H2:=gapVacancyPositive_localSwapPath h hc
  have hHPos:∀j,min k 0≤j→j≤max k 1→|gapPosition h j|≤B+2*(n:ℤ):=by
    intro j hj0 hj1
    have E:=nearestVacancyPathWithin_positionBound H j
    have J:=abs_add_le (gapPosition h j-gapPosition g j) (gapPosition g j)
    rw [sub_add_cancel] at J
    exact J.trans (by linarith [hpos j hj0 hj1])
  have R:=nearestVacancyPathWithin_shift (nearestVacancyPathWithin_reverse H) 1
  have hshift:∀j,min k 0-1≤j→j≤max k 1-1→|gapPosition (gapShift 1 h) j|≤B+2*(n:ℤ)+1:=by
    intro j hj0 hj1
    rw [gapPosition_shift,gapVacancyPositive_centerPosition h hc]
    apply (abs_sub _ _).trans
    have E:=hHPos (1+j) (by omega) (by omega)
    norm_num
    linarith
  have H3:=nearestVacancyPathWithin_local R hshift
  let D:=B+4*((g 0+k.natAbs:ℕ):ℤ)+2
  have E1:B+2*(n:ℤ)≤D:=by unfold D;omega
  have E2:2≤D:=by unfold D;omega
  have E3:B+2*(n:ℤ)+1+2*(n:ℤ)≤D:=by unfold D;omega
  exact ⟨n+3+n,localMarkedGapPath_append (localMarkedGapPath_append (localMarkedGapPath_widen H1 E1) (localMarkedGapPath_widen H2 E2)) (localMarkedGapPath_widen H3 E3),by omega⟩
#print axioms gapPosition_shift
#print axioms gapVacancyPositive_centerPosition
#print axioms localGapAnchorSwap_path
end
end ASEP1D
