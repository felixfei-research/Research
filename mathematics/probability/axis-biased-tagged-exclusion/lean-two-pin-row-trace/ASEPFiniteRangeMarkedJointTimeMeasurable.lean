import ASEPFiniteRangeMarkedExactTagJump
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedRightCountPredJointMeasurable (D:Finset Site) (i:{z:Site // z∈D}) (n:ℕ):
    MeasurableSet {z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal|n∈asepFiniteRangeMarkedRightCountSet D z.1 z.2 i}:=by
  have he:{z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal|n∈asepFiniteRangeMarkedRightCountSet D z.1 z.2 i}=
      ⋃q:ℚ,({z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal|z.2<actualPalmMarkedRatTime q}∩
        {z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal|(asepFiniteRangeMarkedPathState D z.1 (actualPalmMarkedRatTime q)).2 i=n}):=by
    ext z
    simp only [asepFiniteRangeMarkedRightCountSet,Set.mem_setOf_eq,Set.mem_iUnion,Set.mem_inter_iff]
  rw [he]
  apply MeasurableSet.iUnion
  intro q
  apply MeasurableSet.inter
  · exact measurableSet_lt measurable_snd measurable_const
  · exact ((measurable_pi_apply i).comp (measurable_snd.comp ((asepFiniteRangeMarkedPathStateMeasurable D _).comp measurable_fst))) (measurableSet_singleton n)

theorem asepFiniteRangeMarkedRightCountJointMeasurable (D:Finset Site) (i:{z:Site // z∈D}):
    Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal=>asepFiniteRangeMarkedRightCount D z.1 z.2 i):=by
  have h:∀z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal,∃n,n∈asepFiniteRangeMarkedRightCountSet D z.1 z.2 i:=fun z=>asepFiniteRangeMarkedRightCountSetNonempty D z.1 z.2 i
  have H:=measurable_find h (asepFiniteRangeMarkedRightCountPredJointMeasurable D i)
  have he:(fun z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal=>asepFiniteRangeMarkedRightCount D z.1 z.2 i)=fun z=>Nat.find (h z):=by
    funext z
    apply le_antisymm
    · exact Nat.sInf_le (Nat.find_spec (h z))
    · exact Nat.find_min' (h z) (Nat.sInf_mem (asepFiniteRangeMarkedRightCountSetNonempty D z.1 z.2 i))
  rw [he];exact H

theorem asepFiniteRangeMarkedCountRegularizationJointMeasurable (D:Finset Site):
    Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal=>asepFiniteRangeMarkedCountRegularization D z.1 z.2):=
  measurable_pi_lambda _ (asepFiniteRangeMarkedRightCountJointMeasurable D)

theorem asepFiniteRangeMarkedEnvRegularizationJointMeasurable (D:Finset Site):
    Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal=>asepFiniteRangeMarkedEnvRegularization D z.1 z.2):=by
  let f:=fun z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal=>(asepFiniteRangeMarkedClampedEnv D z.1,(z.2:ℝ))
  have hf:Measurable f:=((asepFiniteRangeMarkedClampedEnvMeasurable D).comp measurable_fst).prodMk
      (continuous_subtype_val.measurable.comp measurable_snd)
  exact actualPalmRightConfigJointMeasurable.comp hf

theorem asepFiniteRangeMarkedJointRegularizationJointMeasurable (D:Finset Site):
    Measurable (fun z:(ASEPFiniteRangeMarkedRealTimePath D)×NNReal=>asepFiniteRangeMarkedJointRegularization D z.1 z.2):=
  (asepFiniteRangeMarkedEnvRegularizationJointMeasurable D).prodMk (asepFiniteRangeMarkedCountRegularizationJointMeasurable D)

#print axioms asepFiniteRangeMarkedRightCountPredJointMeasurable
#print axioms asepFiniteRangeMarkedRightCountJointMeasurable
#print axioms asepFiniteRangeMarkedCountRegularizationJointMeasurable
#print axioms asepFiniteRangeMarkedEnvRegularizationJointMeasurable
#print axioms asepFiniteRangeMarkedJointRegularizationJointMeasurable
end
end ASEPTwoPin
