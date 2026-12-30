import ASEP1DNearestGapTransport
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 6000000
def transferVacancy (g:ℤ→ℕ) (i k:ℤ):ℤ→ℕ:=fun j=>if j=i then g j-1 else if j=k then g j+1 else g j
theorem transferVacancy_source (g:ℤ→ℕ) (i k:ℤ):transferVacancy g i k i=g i-1:=by simp [transferVacancy]
theorem transferVacancy_target (g:ℤ→ℕ) (i k:ℤ) (h:i≠k):transferVacancy g i k k=g k+1:=by simp [transferVacancy,h.symm]
theorem transferVacancy_other (g:ℤ→ℕ) (i k j:ℤ) (hi:j≠i) (hk:j≠k):transferVacancy g i k j=g j:=by simp [transferVacancy,hi,hk]
theorem transferVacancy_inverse (g:ℤ→ℕ) (i k:ℤ) (h:i≠k) (hg:0<g i):
    transferVacancy (transferVacancy g i k) k i=g:=by
  ext j
  by_cases hi:j=i
  · subst j
    simp [transferVacancy,h];omega
  · by_cases hk:j=k
    · subst j;simp [transferVacancy,h.symm]
    · simp [transferVacancy,hi,hk]
theorem pureNearestVacancyLeft (g:ℤ→ℕ) (i:ℤ) (hg:0<g i):
    gapDecode (transferVacancy g i (i-1))=markedArrowUpdate (gapPosition g i) 1 (gapDecode g):=by
  let η:=gapDecode g
  have hη:=gapDecode_twoSided g
  have h0:0<gapSequence η i:=by simpa [η,gapSequence_decode] using hg
  have hv:=nearestOrderRightVacant η hη i h0
  have h:=nearestGapTransport η hη i 1 (by norm_num) hv
  rw [←orderPosition_decode g i]
  have htwo:labTwoSided (markedArrowUpdate (orderPosition η i) 1 η):=by
    rw [nearestMarkedOrderArrow_agreement η hη _ _ (by norm_num)]
    exact orderArrowUpdate_twoSided _ _ _ hη
  have he:gapSequence (markedArrowUpdate (orderPosition η i) 1 η)=transferVacancy g i (i-1):=by
    ext j
    have H:=h j
    have hdecode:gapSequence η=g:=gapSequence_decode g
    rw [hdecode] at H
    by_cases hj:j=i
    · subst j
      rw [transferVacancy_source]
      simp only [if_true,if_neg (show i+1≠i by omega),add_zero] at H
      omega
    · by_cases hx:j=i-1
      · subst j
        rw [transferVacancy_target g i (i-1) (by omega)]
        have H1:i-1+1=i:=by omega
        rw [if_pos H1,if_neg (show i-1≠i by omega)] at H
        omega
      · rw [transferVacancy_other g i (i-1) j hj hx]
        rw [if_neg (show j+1≠i by omega),if_neg hj] at H
        omega
  rw [←he,gapDecode_encode _ htwo.1 htwo.2]
theorem pureNearestVacancyRight (g:ℤ→ℕ) (i:ℤ) (hg:0<g i):
    gapDecode (transferVacancy g i (i+1))=markedArrowUpdate (gapPosition g (i+1)) (-1) (gapDecode g):=by
  let η:=gapDecode g
  have hη:=gapDecode_twoSided g
  have h0:0<gapSequence η (i+1-1):=by simpa [η,gapSequence_decode] using hg
  have hv:=nearestOrderLeftVacant η hη (i+1) h0
  have hv':palmOccupation η (orderPosition η (i+1)+(-1))=false:=by simpa [sub_eq_add_neg] using hv
  have h:=nearestGapTransport η hη (i+1) (-1) (by norm_num) hv'
  rw [←orderPosition_decode g (i+1)]
  have htwo:labTwoSided (markedArrowUpdate (orderPosition η (i+1)) (-1) η):=by
    rw [nearestMarkedOrderArrow_agreement η hη _ _ (by norm_num)]
    exact orderArrowUpdate_twoSided _ _ _ hη
  have he:gapSequence (markedArrowUpdate (orderPosition η (i+1)) (-1) η)=transferVacancy g i (i+1):=by
    ext j
    have H:=h j
    have hdecode:gapSequence η=g:=gapSequence_decode g
    rw [hdecode] at H
    by_cases hj:j=i
    · subst j
      rw [transferVacancy_source]
      rw [if_pos rfl,if_neg (show i≠i+1 by omega)] at H
      omega
    · by_cases hx:j=i+1
      · subst j
        rw [transferVacancy_target g i (i+1) (by omega)]
        rw [if_neg (show i+1+1≠i+1 by omega),if_pos rfl] at H
        omega
      · rw [transferVacancy_other g i (i+1) j hj hx]
        rw [if_neg (show j+1≠i+1 by omega),if_neg hx] at H
        omega
  rw [←he,gapDecode_encode _ htwo.1 htwo.2]
#print axioms transferVacancy_inverse
#print axioms pureNearestVacancyLeft
#print axioms pureNearestVacancyRight
end
end ASEP1D
