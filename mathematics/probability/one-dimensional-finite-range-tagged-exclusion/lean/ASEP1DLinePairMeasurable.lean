import ASEP1DActualRankWeakEndpointL2
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem linePairOperator_pair (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (t:NNReal) (h f:LineL2 ρ hρ hρ1):
    inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos t f)=
      ∫a,h (lineObserved m S a 0)*f (lineObserved m S a t) ∂pathLaw S ρ hρ hρ1 p hp:=by
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let H:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos 0
  let P:=lineObservedPullback m S hS ρ hρ hρ1 p hp hpos t
  change inner ℝ h (pullbackPairOperator H P f)=_
  rw [pullbackPairOperator_pair,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [lineObservedPullback_ae m S hS ρ hρ hρ1 p hp hpos 0 h,lineObservedPullback_ae m S hS ρ hρ hρ1 p hp hpos t f] with a ha hb
  change inner ℝ (H h a) (P f a)=_
  rw [ha,hb]
  simp [mul_comm]
theorem linePairOperator_timeMeasurable (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (h f:LineL2 ρ hρ hρ1):
    Measurable (fun t:NNReal=>inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos t f)):=by
  simp_rw [linePairOperator_pair]
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let g:=fun a=>h (lineObserved m S a 0)
  have hg:Measurable g:=(Lp.stronglyMeasurable h).measurable.comp ((lineObserved_adapted m S 0).mono (asepFiniteRangeMarkedNaturalPastLE _ _) le_rfl)
  let F:=fun (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal)=>g a*f (lineObserved m S a t)
  have hm:Measurable (Function.uncurry F):=(hg.comp measurable_fst).mul ((Lp.stronglyMeasurable f).measurable.comp (lineObserved_jointMeasurable m S))
  exact (StronglyMeasurable.integral_prod_left (μ:=μ) hm.stronglyMeasurable).measurable
theorem linePairOperator_timeIntervalIntegrable (m:Bool) (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (h f:LineL2 ρ hρ hρ1) (t:NNReal):
    IntervalIntegrable (fun v:ℝ=>inner ℝ h (linePairOperator m S hS ρ hρ hρ1 p hp hpos v.toNNReal f)) volume 0 (t:ℝ):=by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  apply Integrable.of_bound ((linePairOperator_timeMeasurable m S hS ρ hρ hρ1 p hp hpos h f).comp (show Measurable Real.toNNReal by fun_prop)).stronglyMeasurable.aestronglyMeasurable (‖h‖*‖f‖)
  exact Eventually.of_forall fun v=>by
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (linePairOperator_contract m S hS ρ hρ hρ1 p hp hpos v.toNNReal _) (norm_nonneg _))
#print axioms linePairOperator_pair
#print axioms linePairOperator_timeMeasurable
#print axioms linePairOperator_timeIntervalIntegrable
end
end ASEP1D
