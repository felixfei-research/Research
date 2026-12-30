import ASEP1DRankStepTransition
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin TaggedFiniteRangeRankFlux
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem palmOccupation_eval_measurable (x:ℤ):Measurable (fun η=>palmOccupation η x):=by
  unfold palmOccupation
  split_ifs
  · exact measurable_const
  · exact measurable_pi_apply _
theorem relTagRank_measurable (z:ℤ):Measurable (fun η=>relTagRankIncrement η z):=by
  unfold relTagRankIncrement strictBetweenCount
  have hm:∀x:ℤ,Measurable (fun η=>occupationInt (palmOccupation η) x):=
    fun x=>(measurable_of_countable (fun b:Bool=>if b then (1:ℤ) else 0)).comp (palmOccupation_eval_measurable x)
  have H:Measurable (fun η=>∑x∈Finset.Ioo (min 0 z) (max 0 z),occupationInt (palmOccupation η) x):=Finset.measurable_sum _ (fun x _=>hm x)
  split_ifs
  · exact H
  · exact H.neg
theorem bulkStepMatch_measurable (z a:ℤ):
    MeasurableSet {q:(Site→Bool)×(Site→Bool)|bulkStepMatch q.1 q.2 z a}:=by
  have hg:Measurable (fun u:Site→Bool=>bulkGate z a (lineConfig u)):=by
    unfold bulkGate lineConfig
    split_ifs
    · exact measurable_const
    · have hm:Measurable (fun u:Site→Bool=>(u (lineSite (squeeze a)),u (lineSite (squeeze (a+z))))):=(measurable_pi_apply _).prodMk (measurable_pi_apply _)
      exact (measurable_of_countable (fun b:Bool×Bool=>b.1 && !b.2)).comp hm
  have h1:MeasurableSet {q:(Site→Bool)×(Site→Bool)|bulkGate z a (lineConfig q.1)=true}:=(hg.comp measurable_fst) (measurableSet_singleton _)
  have h2:MeasurableSet {q:(Site→Bool)×(Site→Bool)|lineConfig q.2 (squeeze a)=false}:=((measurable_pi_apply (squeeze a)).comp (lineConfig_measurable.comp measurable_snd)) (measurableSet_singleton _)
  have h3:MeasurableSet {q:(Site→Bool)×(Site→Bool)|lineConfig q.2 (squeeze (a+z))=true}:=((measurable_pi_apply (squeeze (a+z))).comp (lineConfig_measurable.comp measurable_snd)) (measurableSet_singleton _)
  exact h1.inter (h2.inter h3)
theorem rankStepTest_jointMeasurable (S:Finset ℤ):
    Measurable (fun q:ASEPFiniteRangeMarkedState (embeddedSupport S)×ASEPFiniteRangeMarkedState (embeddedSupport S)=>rankStepTest S q.1 q.2):=by
  let T:=ASEPFiniteRangeMarkedState (embeddedSupport S)×ASEPFiniteRangeMarkedState (embeddedSupport S)
  unfold rankStepTest tagStepTest bulkStepTest
  apply Measurable.add
  · apply Finset.measurable_sum
    intro i _
    apply Measurable.ite
    · let f:T→ℕ×ℕ:=fun q=>(q.1.2 i,q.2.2 i)
      have hf:Measurable f:=((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)).prodMk ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
      exact hf (MeasurableSet.of_discrete (s:={x:ℕ×ℕ|x.1<x.2}))
    · exact (measurable_of_countable (fun z:ℤ=>(z:ℝ))).comp ((relTagRank_measurable i.val.1).comp (lineConfig_measurable.comp (measurable_fst.comp measurable_fst)))
    · exact measurable_const
  · apply Measurable.ite
    · have he:{q:T|q.2.2=q.1.2}=⋂i:{z:Site//z∈embeddedSupport S},{q:T|q.2.2 i=q.1.2 i}:=by
        ext q;simp only [Set.mem_setOf_eq,Set.mem_iInter];exact ⟨fun h i=>congrFun h i,fun h=>funext h⟩
      rw [he]
      apply MeasurableSet.iInter;intro i
      let f:T→ℕ×ℕ:=fun q=>(q.2.2 i,q.1.2 i)
      have hf:Measurable f:=((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)).prodMk ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
      exact hf (MeasurableSet.of_discrete (s:={x:ℕ×ℕ|x.1=x.2}))
    · apply Finset.measurable_sum;intro z _
      apply Finset.measurable_sum;intro a _
      apply Measurable.ite
      · exact (bulkStepMatch_measurable z a).preimage ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
      · exact measurable_const
      · exact measurable_const
    · exact measurable_const
#print axioms palmOccupation_eval_measurable
#print axioms relTagRank_measurable
#print axioms bulkStepMatch_measurable
#print axioms rankStepTest_jointMeasurable
end
end ASEP1D
