import ASEP1DAmbientCoefficientRegularity
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def ambientTagOffsetAdapted (S:Finset ℤ) (t:NNReal) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):ℤ:=
  -orderPosition (envAt S a t) (-actualRankIntegerAdapted S t a)
def ambientArrowCoefficientAdapted (S:Finset ℤ) (b w:ℤ) (F:(ℤ→Bool)→ℝ) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  F (orderArrowUpdate (actualAmbientOrderEnvAdapted S t a) (ambientTagOffsetAdapted S t a+b) w)-F (actualAmbientOrderEnvAdapted S t a)
theorem ambientTagOffsetAdapted_measurable (S:Finset ℤ) (t:NNReal):
    @Measurable _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) _ (ambientTagOffsetAdapted S t):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t
  exact (orderPosition_variable_measurable (fun a=>envAt S a t) (fun a=> -actualRankIntegerAdapted S t a)
    (lineConfig_measurable.comp (measurable_fst.comp (asepFiniteRangeMarkedNaturalPastEvaluation _ t t le_rfl)))
    (actualRankIntegerAdapted_measurable S t).neg).neg
theorem ambientTagOffsetAdapted_jointMeasurable (S:Finset ℤ):
    Measurable (fun q:PathTime S=>ambientTagOffsetAdapted S q.2 q.1):=by
  exact (orderPosition_variable_measurable (fun q:PathTime S=>envAt S q.1 q.2) (fun q=> -actualRankIntegerAdapted S q.2 q.1)
    (lineConfig_measurable.comp (asepFiniteRangeMarkedEnvRegularizationJointMeasurable (embeddedSupport S)))
    (actualRankIntegerAdapted_jointMeasurable S).neg).neg
theorem orderArrowUpdate_variable_measurable {α:Type*} [MeasurableSpace α] (η:α→ℤ→Bool) (u:α→ℤ) (w:ℤ) (hη:Measurable η) (hu:Measurable u):
    Measurable (fun a=>orderArrowUpdate (η a) (u a) w):=by
  intro V hV
  have h:{a|orderArrowUpdate (η a) (u a) w∈V}=⋃j:ℤ,{a|u a=j}∩{a|orderArrowUpdate (η a) j w∈V}:=by
    ext a;simp
  change MeasurableSet {a|orderArrowUpdate (η a) (u a) w∈V}
  rw [h]
  exact MeasurableSet.iUnion fun j=>(hu (measurableSet_singleton _)).inter (((orderArrowUpdate_measurable j w).comp hη) hV)
theorem ambientArrowCoefficientAdapted_measurable (S:Finset ℤ) (b w:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F) (t:NNReal):
    @StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t) (fun a=>ambientArrowCoefficientAdapted S b w F a t):=by
  letI:MeasurableSpace (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)):=asepFiniteRangeMarkedNaturalPast (embeddedSupport S) t
  have hη:=actualAmbientOrderEnvAdapted_measurable S t
  have hu:Measurable (fun a=>ambientTagOffsetAdapted S t a+b):=(ambientTagOffsetAdapted_measurable S t).add measurable_const
  exact ((hF.comp (orderArrowUpdate_variable_measurable _ _ w hη hu)).sub (hF.comp hη)).stronglyMeasurable
theorem ambientArrowCoefficientAdapted_jointMeasurable (S:Finset ℤ) (b w:ℤ) (F:(ℤ→Bool)→ℝ) (hF:Measurable F):
    Measurable (fun q:PathTime S=>ambientArrowCoefficientAdapted S b w F q.1 q.2):=by
  have hη:=actualAmbientOrderEnvAdapted_jointMeasurable S
  have hu:Measurable (fun q:PathTime S=>ambientTagOffsetAdapted S q.2 q.1+b):=(ambientTagOffsetAdapted_jointMeasurable S).add measurable_const
  exact (hF.comp (orderArrowUpdate_variable_measurable _ _ w hη hu)).sub (hF.comp hη)
theorem ambientArrowCoefficientAdapted_exactAllAE (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀t:NNReal,∀b w:ℤ,∀F:(ℤ→Bool)→ℝ,
      ambientArrowCoefficientAdapted S b w F a t=ambientArrowCoefficient S b w F a t:=by
  filter_upwards [actualAmbientOrderEnvAdapted_exactAllAE S hS ρ hρ hρ1 p hp,actualRankIntegerAdapted_exactAllAE S hS ρ hρ hρ1 p hp] with a ha hr
  intro t b w F
  unfold ambientArrowCoefficientAdapted ambientArrowCoefficient ambientTagOffsetAdapted ambientTagOffset actualOrderPosition
  rw [ha t,hr t,zero_sub]
  congr 2
  ring
theorem ambientArrowCoefficientAdapted_bound (S:Finset ℤ) (b w:ℤ) (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):
    |ambientArrowCoefficientAdapted S b w F a t|≤2*C:=(abs_sub _ _).trans (by linarith [hC (orderArrowUpdate (actualAmbientOrderEnvAdapted S t a) (ambientTagOffsetAdapted S t a+b) w),hC (actualAmbientOrderEnvAdapted S t a)])
#print axioms ambientTagOffsetAdapted_measurable
#print axioms ambientTagOffsetAdapted_jointMeasurable
#print axioms orderArrowUpdate_variable_measurable
#print axioms ambientArrowCoefficientAdapted_measurable
#print axioms ambientArrowCoefficientAdapted_jointMeasurable
#print axioms ambientArrowCoefficientAdapted_exactAllAE
#print axioms ambientArrowCoefficientAdapted_bound
end
end ASEP1D
