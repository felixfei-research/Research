import ASEP1DRankCorrectedCoefficientCountFree
import ASEP1DRankRawArrowVector
import ASEP1DMarkedPhysicalCylinderCoeff
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
def rankCorrectedLocal (F:(ℤ→Bool)→ℝ) (u z:ℤ) (η:ℤ→Bool):ℝ:=
  markedRankLocal η u z+F (markedArrowUpdate u z η)-F η
theorem rankCorrectedStep_tag (S:Finset ℤ) (z:ℤ) (hz:z∈S) (hz0:z≠0) (F:(ℤ→Bool)→ℝ)
    (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    rankCorrectedStep S (F ∘ lineConfig) u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,none) u)=
      rankCorrectedLocal F 0 z (lineConfig u.1):=by
  unfold rankCorrectedStep rankCorrectedLocal
  rw [rankStepTest_tag S z hz,markedRankLocal_split _ _ _ hz0,asepFiniteRangeMarkedArrowEnvironment]
  simp only [Function.comp_apply,markedArrowUpdate,if_true,bulkGate,ne_eq,not_true_eq_false,false_or,if_false,add_zero]
  rw [tag_update_line z hz0]
  unfold tagDirectionDrift tagUpdate
  cases lineConfig u.1 (squeeze z) <;> simp
theorem rankCorrectedStep_bulk (S:Finset ℤ) (z a:ℤ) (hz:z∈S) (hz0:z≠0) (ha:a≠0) (F:(ℤ→Bool)→ℝ)
    (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    rankCorrectedStep S (F ∘ lineConfig) u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some (lineSite a)) u)=
      rankCorrectedLocal F a z (lineConfig u.1):=by
  unfold rankCorrectedStep rankCorrectedLocal
  rw [rankStepTest_bulk S z a hz hz0,markedRankLocal_split _ _ _ hz0,asepFiniteRangeMarkedArrowEnvironment]
  simp only [Function.comp_apply,markedArrowUpdate,ha,if_false,zero_add,bulk_update_line]
theorem rankCorrectedStep_offline (S:Finset ℤ) (z x y:ℤ) (hy:y≠0) (F:(ℤ→Bool)→ℝ)
    (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    rankCorrectedStep S (F ∘ lineConfig) u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some (x,y)) u)=0:=by
  unfold rankCorrectedStep
  rw [bulkStepTest_offline S z x y hy,asepFiniteRangeMarkedArrowEnvironment]
  simp only [Function.comp_apply,bulk_update_offline z x y hy,zero_add,sub_self]
theorem rankCorrectedStep_bulkZero (S:Finset ℤ) (z:ℤ) (hz:z∈S) (hz0:z≠0) (F:(ℤ→Bool)→ℝ)
    (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    rankCorrectedStep S (F ∘ lineConfig) u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (lineSite z,some (lineSite 0)) u)=0:=by
  unfold rankCorrectedStep
  rw [rankStepTest_bulk S z 0 hz hz0,asepFiniteRangeMarkedArrowEnvironment]
  have H:bulkUpdate z 0 (lineConfig u.1)=lineConfig u.1:=by funext x;simp [bulkUpdate,bulkGate]
  simp [Function.comp_apply,bulk_update_line,bulkGate,H]
theorem rankCorrectedLocal_far (F:(ℤ→Bool)→ℝ) (R:ℤ) (hR:0≤R) (hF:orderPhysicalSupport R F) (u z:ℤ)
    (h: R+|z| < |u|) :rankCorrectedLocal F u z=0:=by
  have hu:u≠0:=by intro he;rw [he,abs_zero] at h;linarith [abs_nonneg z]
  funext η
  unfold rankCorrectedLocal markedArrowUpdate
  change markedRankLocal η u z+F (if u=0 then tagUpdate z η else bulkUpdate z u η)-F η=0
  rw [markedRankLocal_far _ _ _ (by linarith),if_neg hu,bulkUpdate_farPhysical R F hF hR _ u z h]
  ring
#print axioms rankCorrectedStep_tag
#print axioms rankCorrectedStep_bulk
#print axioms rankCorrectedStep_offline
#print axioms rankCorrectedStep_bulkZero
#print axioms rankCorrectedLocal_far
end
end ASEP1D
