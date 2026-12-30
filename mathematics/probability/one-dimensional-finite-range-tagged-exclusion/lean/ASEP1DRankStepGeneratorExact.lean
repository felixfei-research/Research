import ASEP1DRankStepSupport
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankCross_affected (S:Finset ℤ) (z:ℤ) (hz:z∈S):
    (bulkCrossSet z).map lineEmbedding⊆actualPalmBulkAffectedSites (rankStepSupport S) (lineSite z):=by
  intro v hv
  obtain ⟨a,ha,rfl⟩:=Finset.mem_map.mp hv
  obtain ⟨h1,h2,h3⟩:=(bulkCrossSet_iff z a).mp ha
  apply Finset.mem_union_left
  refine Finset.mem_image.mpr ⟨lineSite (squeeze a),?_,?_⟩
  · exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_biUnion.mpr ⟨a,ha,by simp⟩⟩
  · rw [←squeeze_line,unSqueeze_squeeze];rfl
    simpa [lineSite,Prod.mk.injEq] using h1
theorem rankStep_bulkAffectedSum (S:Finset ℤ) (z:ℤ) (hzS:z∈S) (hz:z≠0) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    (∑x∈actualPalmBulkAffectedSites (rankStepSupport S) (lineSite z),
       rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some x) u))=
    bulkDirectionDrift z (lineConfig u.1):=by
  have he:(∑x∈(bulkCrossSet z).map lineEmbedding,rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some x) u))=
      ∑x∈actualPalmBulkAffectedSites (rankStepSupport S) (lineSite z),rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some x) u):=by
    apply Finset.sum_subset (rankCross_affected S z hzS)
    intro x hx hnot
    obtain ⟨a,b⟩:=x
    by_cases hb:b=0
    · subst b
      change rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some (lineSite a)) u)=0
      rw [rankStepTest_bulk S z a hzS hz u,bulkDrift_term_eq]
      have hn:a∉bulkCrossSet z:=fun ha=>hnot (Finset.mem_map.mpr ⟨a,ha,rfl⟩)
      simp [hn]
    · exact bulkStepTest_offline S z a b hb u
  rw [←he,Finset.sum_map]
  have hh:(∑a∈bulkCrossSet z,rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some (lineEmbedding a)) u))=
      ∑a∈bulkCrossSet z,if bulkGate z a (lineConfig u.1) then (relBulkRankIncrement a z:ℝ) else 0:=by
    apply Finset.sum_congr rfl
    intro a ha;exact rankStepTest_bulk S z a hzS hz u
  rw [hh]
  unfold bulkDirectionDrift
  symm
  rw [bulkDrift_direction_eq]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [bulkDrift_term_eq,if_pos ha]
theorem rankStep_generatorExact (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    asepFiniteRangeMarkedLocalGeneratorLinear (embeddedSupport S) (embeddedRate p)
      (fun z=>actualPalmBulkAffectedSites (rankStepSupport S) z) (rankStepObservable S u).1 u=
      (rankDrift S p (lineConfig u.1):ℂ):=by
  change asepFiniteRangeMarkedLocalGenerator (embeddedSupport S) (embeddedRate p)
    (fun z=>actualPalmBulkAffectedSites (rankStepSupport S) z) (rankStepObservable S u).1 u=_
  unfold asepFiniteRangeMarkedLocalGenerator asepFiniteRangeMarkedArrowSum
  simp_rw [rankStepObservable_apply,rankStepTest_self,Complex.ofReal_zero,mul_zero,sub_zero]
  change (∑z∈S.map lineEmbedding,(embeddedRate p z:ℂ)*((∑x∈actualPalmBulkAffectedSites (rankStepSupport S) z,(rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (z,some x) u):ℂ))+(rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (z,none) u):ℂ)))=_
  rw [Finset.sum_map]
  have he:(∑z∈S,((embeddedRate p (lineEmbedding z):ℝ):ℂ)*
    ((∑x∈actualPalmBulkAffectedSites (rankStepSupport S) (lineEmbedding z),(rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineEmbedding z,some x) u):ℂ))+
      (rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineEmbedding z,none) u):ℂ)))=
      ∑z∈S,(p z:ℂ)*((bulkDirectionDrift z (lineConfig u.1):ℂ)+(tagDirectionDrift z (lineConfig u.1):ℂ)):=by
    apply Finset.sum_congr rfl
    intro z hz
    have hn:z≠0:=fun h=>hS (h▸hz)
    change (embeddedRate p (lineSite z):ℂ)*((∑x∈actualPalmBulkAffectedSites (rankStepSupport S) (lineSite z),(rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some x) u):ℂ))+
      (rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,none) u):ℂ))=_
    rw [embeddedRate_line,rankStepTest_tag S z hz u,←Complex.ofReal_sum,rankStep_bulkAffectedSum S z hz hn u]
  rw [he]
  unfold rankDrift rankTagDrift rankBulkDrift tagDirectionDrift bulkDirectionDrift
  push_cast
  simp_rw [mul_add,Finset.sum_add_distrib]
  ring
#print axioms rankCross_affected
#print axioms rankStep_bulkAffectedSum
#print axioms rankStep_generatorExact
end
end ASEP1D
