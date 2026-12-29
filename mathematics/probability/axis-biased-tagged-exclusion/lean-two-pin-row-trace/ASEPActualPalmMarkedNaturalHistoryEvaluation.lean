import ASEPActualPalmMarkedNaturalHistory
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedTimeGridContains (S:Finset NNReal) (hS:S.Nonempty) (r:NNReal) (hr:r∈S):
    ∃j,actualPalmMarkedTimeGrid S hS j=r:=by
  refine ⟨(actualPalmMarkedTimeIso S hS).symm ⟨r,hr⟩,?_⟩
  rw [actualPalmMarkedTimeGridIso,OrderIso.apply_symm_apply]

theorem actualPalmMarkedTimeGridLast (S:Finset NNReal) (s:NNReal) (hs:s∈S) (hS:∀r∈S,r≤s):
    actualPalmMarkedTimeGrid S ⟨s,hs⟩ (Fin.last (actualPalmMarkedTimeSize S))=s:=by
  apply le_antisymm
  · exact hS _ (Finset.orderEmbOfFin_mem _ _ _)
  · obtain ⟨j,hj⟩:=actualPalmMarkedTimeGridContains S ⟨s,hs⟩ s hs
    calc
      s=actualPalmMarkedTimeGrid S ⟨s,hs⟩ j:=hj.symm
      _≤_ :=(actualPalmMarkedTimeGrid S ⟨s,hs⟩).monotone (Fin.le_last j)

theorem actualPalmMarkedNaturalPastEvaluation (s r:NNReal) (hr:r≤s):
    @Measurable ActualPalmMarkedRealTimePath ActualPalmMarkedState (actualPalmMarkedNaturalPast s) _ (fun a=>actualPalmMarkedJointRegularization a r):=by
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
    change actualPalmMarkedJointRegularization a r∈A↔actualPalmMarkedHistoryEval S _ a j∈A
    rw [actualPalmMarkedHistoryEval,hj]

theorem actualPalmMarkedNaturalPastMinimal (s:NNReal) (m:MeasurableSpace ActualPalmMarkedRealTimePath)
    (h:∀r≤s,@Measurable ActualPalmMarkedRealTimePath ActualPalmMarkedState m _ (fun a=>actualPalmMarkedJointRegularization a r)):
    actualPalmMarkedNaturalPast s≤m:=by
  apply MeasurableSpace.generateFrom_le
  intro B hB
  obtain ⟨S,hs,hS,A,hA,rfl⟩:=hB
  exact hA.preimage (measurable_pi_lambda _ fun j=>h _ (hS _ (Finset.orderEmbOfFin_mem _ _ _)))

#print axioms actualPalmMarkedTimeGridContains
#print axioms actualPalmMarkedTimeGridLast
#print axioms actualPalmMarkedNaturalPastEvaluation
#print axioms actualPalmMarkedNaturalPastMinimal
end
end ASEPTwoPin
