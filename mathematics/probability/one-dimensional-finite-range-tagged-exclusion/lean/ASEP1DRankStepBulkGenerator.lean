import ASEP1DRankStepTest
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem bulkMatch_on_update (z a w b:ℤ) (hz:z≠0) (η:Site→Bool)
    (hg:bulkGate z a (lineConfig η)=true):
    bulkStepMatch η (asepFiniteRangeArrowUpdate (lineSite z,some (lineSite a)) η) w b↔w=z∧b=a:=by
  unfold bulkStepMatch
  rw [bulk_update_line]
  constructor
  · rintro ⟨hgate,hdep,harr⟩
    obtain ⟨hb,hbw,hbo,hbwo⟩:=bulkGate_true w b (lineConfig η) hgate
    have hd:=acceptedBulkOccupation z a b hz (lineConfig η) hg
    have ha:=acceptedBulkOccupation z a (b+w) hz (lineConfig η) hg
    unfold palmOccupation at hd ha
    rw [if_neg hb,hdep,hbo] at hd
    rw [if_neg hbw,harr,hbwo] at ha
    have hba:b=a:=by
      by_contra h
      simp [h] at hd
    have hdest:b+w=a+z:=by
      by_contra h
      simp [h,hbw] at ha
    exact ⟨by omega,hba⟩
  · rintro ⟨hw,hb⟩
    subst w
    subst b
    obtain ⟨ha,haz,hao,hazo⟩:=bulkGate_true z a (lineConfig η) hg
    have hd:=acceptedBulkOccupation z a a hz (lineConfig η) hg
    have harr:=acceptedBulkOccupation z a (a+z) hz (lineConfig η) hg
    unfold palmOccupation at hd harr
    rw [if_neg ha] at hd
    rw [if_neg haz] at harr
    have hne:a+z≠a:=by omega
    refine ⟨hg,by simpa using hd,by simpa [hne] using harr⟩
theorem rankStepTest_bulk (S:Finset ℤ) (z a:ℤ) (hzS:z∈S) (hz:z≠0) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some (lineSite a)) u)=
      if bulkGate z a (lineConfig u.1) then (relBulkRankIncrement a z:ℝ) else 0:=by
  by_cases hg:bulkGate z a (lineConfig u.1)=true
  · rw [if_pos hg]
    let v:=asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some (lineSite a)) u
    have hc:v.2=u.2:=by funext i;unfold v;rw [asepFiniteRangeMarkedArrowCount];simp
    have he:v.1=asepFiniteRangeArrowUpdate (lineSite z,some (lineSite a)) u.1:=asepFiniteRangeMarkedArrowEnvironment _ _ _
    change rankStepTest S u v=_
    unfold rankStepTest tagStepTest bulkStepTest
    rw [hc]
    simp only [lt_self_iff_false,ite_false,Finset.sum_const_zero,if_true,zero_add]
    simp_rw [he,bulkMatch_on_update z a _ _ hz u.1 hg]
    rw [Finset.sum_eq_single z]
    · simp only [and_true,true_and,Finset.sum_ite_eq']
      by_cases ha:a∈bulkCrossSet z
      · simp [ha]
      · simp only [ha,if_false]
        obtain ⟨h1,h2,_,_⟩:=bulkGate_true z a (lineConfig u.1) hg
        have hn:jumpCurrent 0 a (a+z)=0:=by by_contra! H;exact ha ((bulkCrossSet_iff z a).mpr ⟨h1,h2,H⟩)
        simp [relBulkRankIncrement,hn]
    · intro w hw he
      simp [he]
    · exact fun h=>False.elim (h hzS)
  · rw [if_neg hg]
    have h:asepFiniteRangeArrowGate (lineSite z,some (lineSite a)) u.1≠true:=by simpa [bulkGate_line] using hg
    rw [show asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some (lineSite a)) u=u by simp [asepFiniteRangeMarkedArrowUpdate,h],rankStepTest_self]
#print axioms bulkMatch_on_update
#print axioms rankStepTest_bulk
end
end ASEP1D
