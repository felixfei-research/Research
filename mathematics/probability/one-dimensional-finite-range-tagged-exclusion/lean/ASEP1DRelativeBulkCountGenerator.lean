import ASEP1DRelativeBulkCountTest
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def relativeBulkRate (p:ℤ→ℝ) (a z:ℤ) (η:ℤ→Bool):ℝ:=if bulkGate z a η=true then p z else 0
theorem relativeBulkCount_generatorExact (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (a z:ℤ) (ha:a≠0) (hzS:z∈S) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    asepFiniteRangeMarkedLocalGeneratorLinear (embeddedSupport S) (embeddedRate p)
      (fun w=>actualPalmBulkAffectedSites (relativeBulkCountSupport a z) w) (relativeBulkCountObservable S a z u).1 u=
      (relativeBulkRate p a z (lineConfig u.1):ℂ):=by
  change asepFiniteRangeMarkedLocalGenerator (embeddedSupport S) (embeddedRate p)
    (fun w=>actualPalmBulkAffectedSites (relativeBulkCountSupport a z) w) (relativeBulkCountObservable S a z u).1 u=_
  unfold asepFiniteRangeMarkedLocalGenerator asepFiniteRangeMarkedArrowSum
  simp_rw [relativeBulkCountObservable_apply,relativeBulkCountTest_self,Complex.ofReal_zero,mul_zero,sub_zero]
  change (∑w∈S.map lineEmbedding,(embeddedRate p w:ℂ)*((∑x∈actualPalmBulkAffectedSites (relativeBulkCountSupport a z) w,
    (relativeBulkCountTest S a z u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (w,some x) u):ℂ))+
    (relativeBulkCountTest S a z u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (w,none) u):ℂ)))=_
  rw [Finset.sum_map]
  change (∑w∈S,(embeddedRate p (lineSite w):ℂ)*((∑x∈actualPalmBulkAffectedSites (relativeBulkCountSupport a z) (lineSite w),(relativeBulkCountTest S a z u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,some x) u):ℂ))+(relativeBulkCountTest S a z u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,none) u):ℂ)))=_
  have hterm:∀w∈S,∀x:Site,(relativeBulkCountTest S a z u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,some x) u):ℂ)=
      if w=z∧x=lineSite a∧bulkGate z a (lineConfig u.1)=true then 1 else 0:=by
    intro w hw x
    have hw0:w≠0:=fun h=>hS (h ▸ hw)
    obtain ⟨b,y⟩:=x
    by_cases hy:y=0
    · subst y
      change (relativeBulkCountTest S a z u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,some (lineSite b)) u):ℂ)=_
      rw [relativeBulkCountTest_bulk S a z b w hw0 u]
      simp [lineSite]
      split_ifs <;> norm_num
    · rw [relativeBulkCountTest_offline S a z w b y hy u]
      simp [lineSite,hy]
  have hA:lineSite a∈actualPalmBulkAffectedSites (relativeBulkCountSupport a z) (lineSite z):=by
    apply Finset.mem_union_left
    refine Finset.mem_image.mpr ⟨lineSite (squeeze a),by simp [relativeBulkCountSupport],?_⟩
    rw [←squeeze_line,unSqueeze_squeeze]
    simpa [lineSite,Prod.mk.injEq] using ha
  unfold relativeBulkRate
  by_cases hg:bulkGate z a (lineConfig u.1)=true
  · rw [if_pos hg]
    rw [Finset.sum_eq_single z]
    · simp only [relativeBulkCountTest_tag S a z z hzS u,Complex.ofReal_zero,add_zero,embeddedRate_line]
      simp_rw [hterm z hzS]
      simp only [and_true,hg,eq_self,true_and]
      rw [Finset.sum_ite_eq',if_pos hA,mul_one]
    · intro w hw hn
      simp only [relativeBulkCountTest_tag S a z w hw u,Complex.ofReal_zero,add_zero]
      simp_rw [hterm w hw,hn,false_and,if_false,Finset.sum_const_zero,mul_zero]
    · exact fun h=>False.elim (h hzS)
  · rw [if_neg hg,Complex.ofReal_zero]
    apply Finset.sum_eq_zero;intro w hw
    simp only [relativeBulkCountTest_tag S a z w hw u,Complex.ofReal_zero,add_zero]
    simp_rw [hterm w hw]
    simp [hg]
#print axioms relativeBulkCount_generatorExact
end
end ASEP1D
