import ASEP1DRankDriftZeroMean
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def tagStepTest (S:Finset ℤ) (u v:ASEPFiniteRangeMarkedState (embeddedSupport S)):ℝ:=
  ∑i:{z:Site//z∈embeddedSupport S},if u.2 i<v.2 i then (relTagRankIncrement (lineConfig u.1) i.val.1:ℝ) else 0
def bulkStepMatch (u v:Site→Bool) (z a:ℤ):Prop:=
  bulkGate z a (lineConfig u)=true ∧ lineConfig v (squeeze a)=false ∧ lineConfig v (squeeze (a+z))=true
def bulkStepTest (S:Finset ℤ) (u v:ASEPFiniteRangeMarkedState (embeddedSupport S)):ℝ:=
  if v.2=u.2 then ∑z∈S,∑a∈bulkCrossSet z,
      if bulkStepMatch u.1 v.1 z a then (relBulkRankIncrement a z:ℝ) else 0 else 0
def rankStepTest (S:Finset ℤ) (u v:ASEPFiniteRangeMarkedState (embeddedSupport S)):ℝ:=tagStepTest S u v+bulkStepTest S u v
theorem bulkStepMatch_self (η:Site→Bool) (z a:ℤ):¬bulkStepMatch η η z a:=by
  rintro ⟨hg,h1,h2⟩
  have H:=bulkGate_true z a (lineConfig η) hg
  rw [H.2.2.1] at h1;contradiction
theorem rankStepTest_self (S:Finset ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):rankStepTest S u u=0:=by
  unfold rankStepTest tagStepTest bulkStepTest
  simp [bulkStepMatch_self]
theorem rankStepTest_tag (S:Finset ℤ) (z:ℤ) (hz:z∈S) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,none) u)=tagDirectionDrift z (lineConfig u.1):=by
  let i:{z:Site//z∈embeddedSupport S}:=⟨lineSite z,Finset.mem_map.mpr ⟨z,hz,rfl⟩⟩
  by_cases hg:asepFiniteRangeArrowGate (lineSite z,none) u.1=true
  · have hc:(asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,none) u).2=asepFiniteRangeCountIncrement (embeddedSupport S) i.val u.2:=by
      simp [asepFiniteRangeMarkedArrowUpdate,hg,asepFiniteRangeMarkedMoved,i]
    have hneq:(asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,none) u).2≠u.2:=by
      intro h
      rw [hc,asepFiniteRangeCountIncrementSubtype] at h
      have he:=congrFun h i
      simp at he
    unfold rankStepTest tagStepTest bulkStepTest
    rw [if_neg hneq,add_zero,hc,asepFiniteRangeCountIncrementSubtype]
    have H:∀j:{z:Site//z∈embeddedSupport S},(u.2 j<Function.update u.2 i (u.2 i+1) j)↔j=i:=by
      intro j;by_cases h:j=i
      · subst j;simp
      · simp [h]
    simp_rw [H]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ,ite_true]
    unfold tagDirectionDrift
    rw [tag_gate_line] at hg
    have hg':lineConfig u.1 (squeeze z)=false:=by cases h:lineConfig u.1 (squeeze z) <;> simp_all
    rw [if_pos hg'];rfl
  · rw [show asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,none) u=u by simp [asepFiniteRangeMarkedArrowUpdate,hg],rankStepTest_self]
    rw [tag_gate_line] at hg
    have hn:lineConfig u.1 (squeeze z)≠false:=by
      intro h;rw [h] at hg;simp at hg
    simp [tagDirectionDrift,hn]
theorem bulkStepTest_offline (S:Finset ℤ) (z x y:ℤ) (hy:y≠0) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some (x,y)) u)=0:=by
  let v:=asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some (x,y)) u
  have hc:v.2=u.2:=by funext i;unfold v;rw [asepFiniteRangeMarkedArrowCount];simp
  have he:lineConfig v.1=lineConfig u.1:=by unfold v;rw [asepFiniteRangeMarkedArrowEnvironment,bulk_update_offline z x y hy u.1]
  change rankStepTest S u v=0
  unfold rankStepTest tagStepTest bulkStepTest
  rw [hc]
  have hb:∀z a:ℤ,¬bulkStepMatch u.1 v.1 z a:=by
    intro z a h;unfold bulkStepMatch at h;rw [he] at h;exact bulkStepMatch_self u.1 z a h
  simp [hb]
#print axioms bulkStepMatch_self
#print axioms rankStepTest_self
#print axioms rankStepTest_tag
#print axioms bulkStepTest_offline
end
end ASEP1D
