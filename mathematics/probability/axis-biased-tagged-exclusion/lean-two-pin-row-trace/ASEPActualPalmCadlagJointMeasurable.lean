import ASEPActualPalmCadlagProductLaw
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmRightTrueJointMeasurable (x:Site):
    MeasurableSet {z:ActualPalmRealTimePath×ℝ|actualPalmRightTrue z.2 x z.1}:=by
  let A:=fun u:ℚ=>{z:ActualPalmRealTimePath×ℝ|z.2<(u:ℝ)}∩
    ⋂q:ℚ,({z:ActualPalmRealTimePath×ℝ|z.2<(q:ℝ)∧(q:ℝ)<(u:ℝ)}ᶜ∪{z|z.1 ((q:ℝ),x)=true})
  have hA:∀u,MeasurableSet (A u):=by
    intro u
    unfold A
    apply (measurableSet_lt measurable_snd measurable_const).inter
    apply MeasurableSet.iInter
    intro q
    apply MeasurableSet.union
    · apply MeasurableSet.compl
      by_cases h:(q:ℝ)<(u:ℝ)
      · simpa only [h,and_true] using measurableSet_lt measurable_snd (measurable_const (a:=(q:ℝ)))
      · simp [h]
    · have hm:Measurable (fun z:ActualPalmRealTimePath×ℝ=>z.1 ((q:ℝ),x)):=(measurable_pi_apply _).comp measurable_fst
      exact hm (measurableSet_singleton true)
  have he:{z:ActualPalmRealTimePath×ℝ|actualPalmRightTrue z.2 x z.1}=⋃u,A u:=by
    ext z
    unfold actualPalmRightTrue A
    simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff,mem_iInter,mem_union,mem_compl_iff]
    constructor
    · rintro ⟨u,hu,hu'⟩
      refine ⟨u,hu,fun q=>?_⟩
      by_cases h:z.2<(q:ℝ)∧(q:ℝ)<(u:ℝ)
      · exact Or.inr (hu' q h.1 h.2)
      · exact Or.inl h
    · rintro ⟨u,hu,h⟩
      exact ⟨u,hu,fun q hq hqu=>(h q).resolve_left (fun hn=>hn ⟨hq,hqu⟩)⟩
  rw [he]
  exact MeasurableSet.iUnion hA

theorem actualPalmRightValueJointMeasurable (x:Site):
    Measurable (fun z:ActualPalmRealTimePath×ℝ=>actualPalmRightValue z.1 z.2 x):=
  Measurable.ite (actualPalmRightTrueJointMeasurable x) measurable_const measurable_const

theorem actualPalmRightConfigJointMeasurable:
    Measurable (fun z:ActualPalmRealTimePath×ℝ=>fun x:Site=>actualPalmRightValue z.1 z.2 x):=
  measurable_pi_lambda _ actualPalmRightValueJointMeasurable

#print axioms actualPalmRightTrueJointMeasurable
#print axioms actualPalmRightValueJointMeasurable
#print axioms actualPalmRightConfigJointMeasurable
end
end ASEPTwoPin
