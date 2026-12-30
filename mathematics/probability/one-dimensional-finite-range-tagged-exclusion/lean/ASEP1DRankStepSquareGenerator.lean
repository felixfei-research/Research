import ASEP1DActualRankMartingale
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def rankSquareCoefficient (S:Finset ℤ) (p:ℤ→ℝ) (η:ℤ→Bool):ℝ:=
  ∑z∈S,p z*((tagDirectionDrift z η)^2+∑a∈bulkCrossSet z,if bulkGate z a η then (relBulkRankIncrement a z:ℝ)^2 else 0)
theorem rankStepSquare_support (S:Finset ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    asepFiniteRangeMarkedSupport (embeddedSupport S) (rankStepSupport S) (fun v=>(((rankStepTest S u v)^2:ℝ):ℂ)):=by
  intro η ξ c h
  have he:=rankStep_support S u η ξ c h
  exact congrArg (fun z:ℂ=>(((z.re)^2:ℝ):ℂ)) he
def rankStepSquareObservable (S:Finset ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):asepFiniteRangeMarkedSupClosure (embeddedSupport S):=
  ⟨asepFiniteRangeMarkedBoundedOf (embeddedSupport S) (fun v=>(((rankStepTest S u v)^2:ℝ):ℂ)) ((rankStepBound S)^2)
    (fun v=>by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have H:=rankStepTest_bound S u v
      exact sq_le_sq' ((neg_le_neg H).trans (neg_abs_le _)) ((le_abs_self _).trans H)),
    (asepFiniteRangeMarkedSubmodule (embeddedSupport S)).le_topologicalClosure ⟨rankStepSupport S,rankStepSquare_support S u⟩⟩
theorem rankStepSquareObservable_apply (S:Finset ℤ) (u v:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    (rankStepSquareObservable S u).1 v=((rankStepTest S u v)^2:ℝ):=rfl
theorem rankStep_square_bulkAffectedSum (S:Finset ℤ) (z:ℤ) (hzS:z∈S) (hz:z≠0) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    (∑x∈actualPalmBulkAffectedSites (rankStepSupport S) (lineSite z),
       (rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some x) u))^2)=
    ∑a∈bulkCrossSet z,if bulkGate z a (lineConfig u.1) then (relBulkRankIncrement a z:ℝ)^2 else 0:=by
  have he:(∑x∈(bulkCrossSet z).map lineEmbedding,(rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some x) u))^2)=
      ∑x∈actualPalmBulkAffectedSites (rankStepSupport S) (lineSite z),(rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some x) u))^2:=by
    apply Finset.sum_subset (rankCross_affected S z hzS)
    intro x hx hnot
    obtain ⟨a,b⟩:=x
    by_cases hb:b=0
    · subst b
      change (rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some (lineSite a)) u))^2=0
      rw [rankStepTest_bulk S z a hzS hz u,bulkDrift_term_eq]
      have hn:a∉bulkCrossSet z:=fun ha=>hnot (Finset.mem_map.mpr ⟨a,ha,rfl⟩)
      simp [hn]
    · rw [bulkStepTest_offline S z a b hb u];norm_num
  rw [←he,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a ha
  change (rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some (lineSite a)) u))^2=_
  rw [rankStepTest_bulk S z a hzS hz u]
  split_ifs <;> simp
theorem rankStepSquare_generatorExact (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    asepFiniteRangeMarkedLocalGeneratorLinear (embeddedSupport S) (embeddedRate p)
      (fun z=>actualPalmBulkAffectedSites (rankStepSupport S) z) (rankStepSquareObservable S u).1 u=
      (rankSquareCoefficient S p (lineConfig u.1):ℂ):=by
  change asepFiniteRangeMarkedLocalGenerator (embeddedSupport S) (embeddedRate p)
    (fun z=>actualPalmBulkAffectedSites (rankStepSupport S) z) (rankStepSquareObservable S u).1 u=_
  unfold asepFiniteRangeMarkedLocalGenerator asepFiniteRangeMarkedArrowSum
  simp_rw [rankStepSquareObservable_apply,rankStepTest_self,zero_pow (by norm_num:2≠0),Complex.ofReal_zero,mul_zero,sub_zero]
  change (∑z∈S.map lineEmbedding,(embeddedRate p z:ℂ)*((∑x∈actualPalmBulkAffectedSites (rankStepSupport S) z,((rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (z,some x) u))^2:ℝ):ℂ)+((rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (z,none) u))^2:ℝ)))=_
  rw [Finset.sum_map]
  unfold rankSquareCoefficient
  push_cast
  apply Finset.sum_congr rfl
  intro z hz
  have hn:z≠0:=fun h=>hS (h▸hz)
  simp_rw [←Complex.ofReal_pow]
  change (embeddedRate p (lineSite z):ℂ)*((∑x∈actualPalmBulkAffectedSites (rankStepSupport S) (lineSite z),((rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some x) u))^2:ℝ):ℂ)+((rankStepTest S u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,none) u))^2:ℝ))=_
  rw [embeddedRate_line,rankStepTest_tag S z hz u,←Complex.ofReal_sum,rankStep_square_bulkAffectedSum S z hz hn u]
  push_cast
  ring
#print axioms rankStepSquare_support
#print axioms rankStepSquareObservable_apply
#print axioms rankStep_square_bulkAffectedSum
#print axioms rankStepSquare_generatorExact
end
end ASEP1D
