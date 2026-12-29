import ASEPActualPalmMarkedExactTagJump
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedRightCountPredJointMeasurable (i:Fin 4) (n:ℕ):
    MeasurableSet {z:ActualPalmMarkedRealTimePath×NNReal|n∈actualPalmMarkedRightCountSet z.1 z.2 i}:=by
  have he:{z:ActualPalmMarkedRealTimePath×NNReal|n∈actualPalmMarkedRightCountSet z.1 z.2 i}=
      ⋃q:ℚ,({z:ActualPalmMarkedRealTimePath×NNReal|z.2<actualPalmMarkedRatTime q}∩
        {z:ActualPalmMarkedRealTimePath×NNReal|(actualPalmMarkedPathState z.1 (actualPalmMarkedRatTime q)).2 i=n}):=by
    ext z
    simp only [actualPalmMarkedRightCountSet,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff]
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_snd measurable_const
  · exact ((measurable_pi_apply i).comp (measurable_snd.comp ((actualPalmMarkedPathStateMeasurable _).comp measurable_fst))) (measurableSet_singleton n)

theorem actualPalmMarkedRightCountJointMeasurable (i:Fin 4):
    Measurable (fun z:ActualPalmMarkedRealTimePath×NNReal=>actualPalmMarkedRightCount z.1 z.2 i):=by
  have h:∀z:ActualPalmMarkedRealTimePath×NNReal,∃n,n∈actualPalmMarkedRightCountSet z.1 z.2 i:=fun z=>actualPalmMarkedRightCountSetNonempty z.1 z.2 i
  have H:=measurable_find h (actualPalmMarkedRightCountPredJointMeasurable i)
  have he:(fun z:ActualPalmMarkedRealTimePath×NNReal=>actualPalmMarkedRightCount z.1 z.2 i)=fun z=>Nat.find (h z):=by
    funext z
    apply le_antisymm
    · exact Nat.sInf_le (Nat.find_spec (h z))
    · exact Nat.find_min' (h z) (Nat.sInf_mem (actualPalmMarkedRightCountSetNonempty z.1 z.2 i))
  rw [he];exact H

theorem actualPalmMarkedCountRegularizationJointMeasurable:
    Measurable (fun z:ActualPalmMarkedRealTimePath×NNReal=>actualPalmMarkedCountRegularization z.1 z.2):=
  measurable_pi_lambda _ actualPalmMarkedRightCountJointMeasurable

theorem actualPalmMarkedEnvRegularizationJointMeasurable:
    Measurable (fun z:ActualPalmMarkedRealTimePath×NNReal=>actualPalmMarkedEnvRegularization z.1 z.2):=by
  let f:=fun z:ActualPalmMarkedRealTimePath×NNReal=>(actualPalmMarkedClampedEnv z.1,(z.2:ℝ))
  have hf:Measurable f:=(actualPalmMarkedClampedEnvMeasurable.comp measurable_fst).prodMk
      (continuous_subtype_val.measurable.comp measurable_snd)
  exact actualPalmRightConfigJointMeasurable.comp hf

theorem actualPalmMarkedJointRegularizationJointMeasurable:
    Measurable (fun z:ActualPalmMarkedRealTimePath×NNReal=>actualPalmMarkedJointRegularization z.1 z.2):=
  actualPalmMarkedEnvRegularizationJointMeasurable.prodMk actualPalmMarkedCountRegularizationJointMeasurable

#print axioms actualPalmMarkedRightCountPredJointMeasurable
#print axioms actualPalmMarkedRightCountJointMeasurable
#print axioms actualPalmMarkedCountRegularizationJointMeasurable
#print axioms actualPalmMarkedEnvRegularizationJointMeasurable
#print axioms actualPalmMarkedJointRegularizationJointMeasurable
end
end ASEPTwoPin
