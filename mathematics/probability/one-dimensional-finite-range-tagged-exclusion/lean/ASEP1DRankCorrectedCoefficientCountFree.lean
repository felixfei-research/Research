import ASEP1DRankCorrectedCoefficientMeasurable
import ASEP1DRankStepBulkGenerator
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 4000000
theorem rankStepArrow_countFree (S:Finset ℤ) (hS:0∉S) (z:Site) (hz:z∈embeddedSupport S) (x:Option Site)
    (η:Site→Bool) (c d:ASEPFiniteRangeCountRegister (embeddedSupport S)):
    rankStepTest S (η,c) (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (z,x) (η,c))=
      rankStepTest S (η,d) (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (z,x) (η,d)):=by
  obtain ⟨w,hw,rfl⟩:=Finset.mem_map.mp hz
  change lineSite w∈embeddedSupport S at hz
  have hw0:w≠0:=fun h=>hS (h▸hw)
  change rankStepTest S (η,c) (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,x) (η,c))=rankStepTest S (η,d) (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,x) (η,d))
  cases x with
  | none=>rw [rankStepTest_tag S w hw,rankStepTest_tag S w hw]
  | some x=>
    obtain ⟨u,v⟩:=x
    by_cases hv:v=0
    · subst v
      change rankStepTest S (η,c) (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,some (lineSite u)) (η,c))=rankStepTest S (η,d) (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite w,some (lineSite u)) (η,d))
      rw [rankStepTest_bulk S w u hw hw0,rankStepTest_bulk S w u hw hw0]
    · rw [bulkStepTest_offline S w u v hv,bulkStepTest_offline S w u v hv]
theorem rankCorrectedStepArrow_countFree (S:Finset ℤ) (hS:0∉S) (z:Site) (hz:z∈embeddedSupport S) (x:Option Site)
    (F:(Site→Bool)→ℝ) (η:Site→Bool) (c d:ASEPFiniteRangeCountRegister (embeddedSupport S)):
    rankCorrectedStep S F (η,c) (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (z,x) (η,c))=
      rankCorrectedStep S F (η,d) (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (z,x) (η,d)):=by
  unfold rankCorrectedStep
  rw [rankStepArrow_countFree S hS z hz x η c d,asepFiniteRangeMarkedArrowEnvironment,asepFiniteRangeMarkedArrowEnvironment]
theorem rankCorrectedCoefficient_countFree (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (F:(Site→Bool)→ℝ) (V:Finset Site)
    (η:Site→Bool) (c d:ASEPFiniteRangeCountRegister (embeddedSupport S)):
    rankCorrectedCoefficient S p F V (η,c)=rankCorrectedCoefficient S p F V (η,d):=by
  unfold rankCorrectedCoefficient
  apply Finset.sum_congr rfl
  intro z hz
  congr 1
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl;intro x hx
    rw [rankCorrectedStepArrow_countFree S hS z hz (some x) F η c d]
  · rw [rankCorrectedStepArrow_countFree S hS z hz none F η c d]
#print axioms rankStepArrow_countFree
#print axioms rankCorrectedStepArrow_countFree
#print axioms rankCorrectedCoefficient_countFree
end
end ASEP1D
