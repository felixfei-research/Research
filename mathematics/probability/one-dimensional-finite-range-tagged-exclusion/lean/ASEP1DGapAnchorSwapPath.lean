import ASEP1DMarkedGapPath
import ASEP1DGapVacancyActivation
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
theorem tagVacancySwapRight_path (η:ℤ→Bool) (hη:labTwoSided η) (h1:palmOccupation η 1=true) (h2:palmOccupation η 2=false):
    MarkedGapPath (gapSequence η) (gapSequence (orderReroot η 1)) 3:=by
  let a:=tagUpdate 2 η
  let b:=bulkUpdate (-1) (-1) a
  obtain ⟨ha,hb,hc,hfin⟩:=tagVacancyLoopRight η hη h1 h2
  obtain ⟨b0,b1,b2,b3⟩:=bulkGate_true (-1) (-1) a hb
  have H1:palmOccupation η 0=true∧palmOccupation η (0+2)=false:=⟨by simp [palmOccupation],by simpa using h2⟩
  have H2:palmOccupation a (-1)=true∧palmOccupation a (-1+(-1))=false:=
    ⟨by simpa [palmOccupation,b0] using b2,by simpa [palmOccupation,b1] using b3⟩
  have H3:palmOccupation b 0=true∧palmOccupation b (0+(-1))=false:=⟨by simp [palmOccupation],by simpa [palmOccupation] using hc⟩
  have H:=markedGapPath_three η a b (tagUpdate (-1) b) hη 0 2 (-1) (-1) 0 (-1)
    (by norm_num) (by norm_num) (by norm_num) H1 (by simp [a,markedArrowUpdate]) H2
    (by simp [b,markedArrowUpdate]) H3 (by simp [markedArrowUpdate])
  rwa [hfin] at H
theorem tagVacancySwapLeft_path (η:ℤ→Bool) (hη:labTwoSided η) (h1:palmOccupation η 1=true) (h2:palmOccupation η (-1)=false):
    MarkedGapPath (gapSequence η) (gapSequence (orderReroot η 1)) 3:=by
  let a:=bulkUpdate (-2) 1 η
  let b:=tagUpdate 1 a
  obtain ⟨ha,hb,hc,hfin⟩:=tagVacancyLoopLeft η hη h1 h2
  obtain ⟨c0,c1,c2,c3⟩:=bulkGate_true 1 (-2) b hc
  have H1:palmOccupation η 1=true∧palmOccupation η (1+(-2))=false:=⟨h1,by simpa using h2⟩
  have H2:palmOccupation a 0=true∧palmOccupation a (0+1)=false:=⟨by simp [palmOccupation],by simpa [palmOccupation] using hb⟩
  have H3:palmOccupation b (-2)=true∧palmOccupation b (-2+1)=false:=
    ⟨by simpa [palmOccupation,c0] using c2,by simpa [palmOccupation,c1] using c3⟩
  have H:=markedGapPath_three η a b (bulkUpdate 1 (-2) b) hη 1 (-2) 0 1 (-2) 1
    (by norm_num) (by norm_num) (by norm_num) H1 (by simp [a,markedArrowUpdate]) H2
    (by simp [b,markedArrowUpdate]) H3 (by simp [markedArrowUpdate])
  rwa [hfin] at H
theorem gapVacancyPositive_swapPath (g:ℤ→ℕ) (hc:0<gapVacancyWeight g):
    MarkedGapPath g (gapShift 1 g) 3:=by
  let η:=gapDecode g
  have hη:=gapDecode_twoSided g
  have he:gapSequence η=g:=gapSequence_decode g
  have he1:gapSequence (orderReroot η 1)=gapShift 1 g:=by
    ext j
    rw [gapSequence_reroot η 1 j hη.1 hη.2,he]
    rfl
  have h0:g 0=0:=by
    by_contra! h
    simp [gapVacancyWeight,h] at hc
  have h1:palmOccupation η 1=true:=(gapZero_iff_nextOccupied η hη).mp (by rwa [he])
  by_cases hL:0<g (-1)
  · have h2:palmOccupation η (-1)=false:=(gapPrevPositive_iff_prevVacant η hη).mp (by rwa [he])
    have H:=tagVacancySwapLeft_path η hη h1 h2
    rwa [he,he1] at H
  · have hR:0<g 1:=by
      by_contra! h
      simp [gapVacancyWeight,h0,hL,not_lt.mpr h] at hc
    have h2:palmOccupation η 2=false:=(gapNextPositive_iff_secondVacant η hη (by rwa [he])).mp (by rwa [he])
    have H:=tagVacancySwapRight_path η hη h1 h2
    rwa [he,he1] at H
theorem gapAnchorSwap_boundedPath (g:ℤ→ℕ) (k:ℤ) (hk:0<g k):
    ∃n,MarkedGapPath g (gapShift 1 g) n∧n≤2*(g 0+k.natAbs)+3:=by
  obtain ⟨h,n,H,hc,hn⟩:=vacancyActivation_path g k hk
  have H1:=nearestVacancyPath_marked H
  have H2:=gapVacancyPositive_swapPath h hc
  have H3:=nearestVacancyPath_marked (nearestVacancyPath_shift (nearestVacancyPath_reverse H) 1)
  exact ⟨n+3+n,markedGapPath_append (markedGapPath_append H1 H2) H3,by omega⟩
#print axioms tagVacancySwapRight_path
#print axioms tagVacancySwapLeft_path
#print axioms gapVacancyPositive_swapPath
#print axioms gapAnchorSwap_boundedPath
end
end ASEP1D
