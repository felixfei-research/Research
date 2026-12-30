import ASEP1DOrderGeneratorSupportStationary
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def relativeBulkCountTest (S:Finset ℤ) (a z:ℤ) (u v:ASEPFiniteRangeMarkedState (embeddedSupport S)):ℝ:=
  if v.2=u.2∧bulkStepMatch u.1 v.1 z a then 1 else 0
def relativeBulkCountSupport (a z:ℤ):Finset Site:={lineSite (squeeze a),lineSite (squeeze (a+z))}
theorem relativeBulkCountTest_self (S:Finset ℤ) (a z:ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    relativeBulkCountTest S a z u u=0:=by simp [relativeBulkCountTest,bulkStepMatch_self]
theorem relativeBulkCountTest_nonneg (S:Finset ℤ) (a z:ℤ) (u v:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    0≤relativeBulkCountTest S a z u v:=by unfold relativeBulkCountTest;split_ifs <;> norm_num
theorem relativeBulkCountTest_bound (S:Finset ℤ) (a z:ℤ) (u v:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    |relativeBulkCountTest S a z u v|≤1:=by unfold relativeBulkCountTest;split_ifs <;> norm_num
theorem relativeBulkCountTest_support (S:Finset ℤ) (a z:ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    asepFiniteRangeMarkedSupport (embeddedSupport S) (relativeBulkCountSupport a z) (fun v=>(relativeBulkCountTest S a z u v:ℂ)):=by
  intro η ξ c h
  have h1:=h (lineSite (squeeze a)) (by simp [relativeBulkCountSupport])
  have h2:=h (lineSite (squeeze (a+z))) (by simp [relativeBulkCountSupport])
  unfold relativeBulkCountTest bulkStepMatch lineConfig
  simp [h1,h2]
def relativeBulkCountObservable (S:Finset ℤ) (a z:ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):asepFiniteRangeMarkedSupClosure (embeddedSupport S):=
  ⟨asepFiniteRangeMarkedBoundedOf (embeddedSupport S) (fun v=>(relativeBulkCountTest S a z u v:ℂ)) 1 (fun v=>by simpa [Complex.norm_real,Real.norm_eq_abs] using relativeBulkCountTest_bound S a z u v),
    (asepFiniteRangeMarkedSubmodule (embeddedSupport S)).le_topologicalClosure ⟨relativeBulkCountSupport a z,relativeBulkCountTest_support S a z u⟩⟩
theorem relativeBulkCountObservable_apply (S:Finset ℤ) (a z:ℤ) (u v:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    (relativeBulkCountObservable S a z u).1 v=(relativeBulkCountTest S a z u v:ℂ):=rfl
theorem relativeBulkCountObservable_norm (S:Finset ℤ) (a z:ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    ‖relativeBulkCountObservable S a z u‖≤1:=by
  apply lp.norm_le_of_forall_le (by norm_num)
  intro v;change ‖(relativeBulkCountObservable S a z u).1 v‖≤1
  rw [relativeBulkCountObservable_apply];simpa [Complex.norm_real,Real.norm_eq_abs] using relativeBulkCountTest_bound S a z u v
theorem relativeBulkCountTest_tag (S:Finset ℤ) (a z w:ℤ) (hw:w∈S) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    relativeBulkCountTest S a z u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,none) u)=0:=by
  let i:{z:Site//z∈embeddedSupport S}:=⟨lineSite w,Finset.mem_map.mpr ⟨w,hw,rfl⟩⟩
  by_cases hg:asepFiniteRangeArrowGate (lineSite w,none) u.1=true
  · have hc:(asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,none) u).2=asepFiniteRangeCountIncrement (embeddedSupport S) i.val u.2:=by
      simp [asepFiniteRangeMarkedArrowUpdate,hg,asepFiniteRangeMarkedMoved,i]
    have hneq:(asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,none) u).2≠u.2:=by
      intro h
      rw [hc,asepFiniteRangeCountIncrementSubtype] at h
      have he:=congrFun h i;simp at he
    unfold relativeBulkCountTest;rw [if_neg (fun h=>hneq h.1)]
  · rw [show asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,none) u=u by simp [asepFiniteRangeMarkedArrowUpdate,hg],relativeBulkCountTest_self]
theorem relativeBulkCountTest_bulk (S:Finset ℤ) (a z b w:ℤ) (hw:w≠0) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    relativeBulkCountTest S a z u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,some (lineSite b)) u)=
      if w=z∧b=a∧bulkGate z a (lineConfig u.1)=true then 1 else 0:=by
  by_cases hg:bulkGate w b (lineConfig u.1)=true
  · let v:=asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,some (lineSite b)) u
    have hc:v.2=u.2:=by funext i;unfold v;rw [asepFiniteRangeMarkedArrowCount];simp
    have he:v.1=asepFiniteRangeArrowUpdate (lineSite w,some (lineSite b)) u.1:=asepFiniteRangeMarkedArrowEnvironment _ _ _
    change relativeBulkCountTest S a z u v=_
    unfold relativeBulkCountTest
    rw [hc,he,bulkMatch_on_update w b z a hw u.1 hg]
    by_cases heq:w=z∧b=a
    · obtain ⟨rfl,rfl⟩:=heq;simp [hg]
    · rw [if_neg (fun h=>heq ⟨h.2.1.symm,h.2.2.symm⟩),if_neg (fun h=>heq ⟨h.1,h.2.1⟩)]
  · have h:asepFiniteRangeArrowGate (lineSite w,some (lineSite b)) u.1≠true:=by simpa [bulkGate_line] using hg
    rw [show asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,some (lineSite b)) u=u by simp [asepFiniteRangeMarkedArrowUpdate,h],relativeBulkCountTest_self]
    split_ifs with H
    · obtain ⟨rfl,rfl,H⟩:=H;contradiction
    · rfl
theorem relativeBulkCountTest_offline (S:Finset ℤ) (a z w b y:ℤ) (hy:y≠0) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    relativeBulkCountTest S a z u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,some (b,y)) u)=0:=by
  unfold relativeBulkCountTest
  apply if_neg
  intro H
  have H1:=H.2
  unfold bulkStepMatch at H1
  rw [asepFiniteRangeMarkedArrowEnvironment,bulk_update_offline w b y hy] at H1
  exact bulkStepMatch_self u.1 z a H1
#print axioms relativeBulkCountTest_self
#print axioms relativeBulkCountTest_nonneg
#print axioms relativeBulkCountTest_bound
#print axioms relativeBulkCountTest_support
#print axioms relativeBulkCountObservable_apply
#print axioms relativeBulkCountObservable_norm
#print axioms relativeBulkCountTest_tag
#print axioms relativeBulkCountTest_bulk
#print axioms relativeBulkCountTest_offline
end
end ASEP1D
