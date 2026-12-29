import ASEPFiniteRangeMarkedNaturalHistory
import ASEPActualPalmMarkedNaturalHistoryEvaluation
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedNaturalPastEvaluation (D:Finset Site) (s r:NNReal) (hr:r≤s):
    @Measurable (ASEPFiniteRangeMarkedRealTimePath D) (ASEPFiniteRangeMarkedState D) (asepFiniteRangeMarkedNaturalPast D s) _ (fun a=>asepFiniteRangeMarkedJointRegularization D a r):=by
  intro A hA
  apply MeasurableSpace.measurableSet_generateFrom
  let S:Finset NNReal:={r,s}
  have hs:s∈S:=by simp [S]
  have hR:r∈S:=by simp [S]
  obtain ⟨j,hj⟩:=actualPalmMarkedTimeGridContains S ⟨s,hs⟩ r hR
  refine ⟨S,hs,?_,(fun h=>h j) ⁻¹' A,hA.preimage (measurable_pi_apply j),?_⟩
  · intro v hv
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl
    · exact hr
    · exact le_rfl
  · ext a
    change asepFiniteRangeMarkedJointRegularization D a r∈A↔asepFiniteRangeMarkedHistoryEval D S _ a j∈A
    rw [asepFiniteRangeMarkedHistoryEval,hj]

theorem asepFiniteRangeMarkedNaturalPastMinimal (D:Finset Site) (s:NNReal) (m:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath D))
    (h:∀r≤s,@Measurable (ASEPFiniteRangeMarkedRealTimePath D) (ASEPFiniteRangeMarkedState D) m _ (fun a=>asepFiniteRangeMarkedJointRegularization D a r)):
    asepFiniteRangeMarkedNaturalPast D s≤m:=by
  apply MeasurableSpace.generateFrom_le
  intro B hB
  obtain ⟨S,hs,hS,A,hA,rfl⟩:=hB
  exact hA.preimage (measurable_pi_lambda _ fun j=>h _ (hS _ (Finset.orderEmbOfFin_mem _ _ _)))

#print axioms asepFiniteRangeMarkedNaturalPastEvaluation
#print axioms asepFiniteRangeMarkedNaturalPastMinimal
end
end ASEPTwoPin
