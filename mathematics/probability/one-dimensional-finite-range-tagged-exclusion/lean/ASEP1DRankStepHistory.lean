import ASEP1DRankStepMeasurable
import ASEP1DRankStepTransition
import ASEPFiniteRangeMarkedHistoryPairUniformError
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem bulkGate_measurable (z a:ℤ):Measurable (bulkGate z a):=by
  unfold bulkGate
  split_ifs
  · exact measurable_const
  · have hm:Measurable (fun η:ℤ→Bool=>(η (squeeze a),η (squeeze (a+z)))):=(measurable_pi_apply _).prodMk (measurable_pi_apply _)
    exact (Measurable.of_discrete (f:=fun x:Bool×Bool=>x.1 && !x.2)).comp hm
theorem rankDrift_measurable (S:Finset ℤ) (p:ℤ→ℝ):Measurable (rankDrift S p):=by
  unfold rankDrift rankTagDrift rankBulkDrift
  apply Measurable.add
  · apply Finset.measurable_sum;intro z _
    apply measurable_const.mul
    exact Measurable.ite ((measurable_pi_apply (squeeze z) : Measurable (fun η:ℤ→Bool=>η (squeeze z))) (MeasurableSet.of_discrete (s:={false}))) (Measurable.of_discrete.comp (relTagRank_measurable z)) measurable_const
  · apply Finset.measurable_sum;intro z _
    apply measurable_const.mul
    apply Finset.measurable_sum;intro a _
    exact Measurable.ite ((bulkGate_measurable z a) (MeasurableSet.of_discrete (s:={true}))) measurable_const measurable_const
theorem rankStep_history_firstOrder (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s d:NNReal) (hd:0<d) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s):
    |(∫a in B,rankStepTest S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s)
      (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (s+d)) ∂pathLaw S ρ hρ hρ1 p hp)-
      ∫a in B,(d:ℝ)*rankDrift S p (envAt S a s) ∂pathLaw S ρ hρ hρ1 p hp|
      ≤rankTaylorErrorConstant S p*(d:ℝ)^2:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let K:=asepFiniteRangeMarkedMarkovKernel D q (embeddedRate_nonneg p hp) (d:ℝ) d.2
  let f:=fun z:ASEPFiniteRangeMarkedState D×ASEPFiniteRangeMarkedState D=>rankStepTest S z.1 z.2
  let g:=fun u:ASEPFiniteRangeMarkedState D=>(d:ℝ)*rankDrift S p (lineConfig u.1)
  let C:=rankTaylorErrorConstant S p*(d:ℝ)^2
  let U:=rankStepBound S+C
  have hc:0≤C:=mul_nonneg (rankTaylorErrorConstant_nonneg S p) (sq_nonneg _)
  have hm:0≤rankStepBound S:=by unfold rankStepBound;positivity
  have he:∀u,|(∫v,f (u,v) ∂K u)-g u|≤C:=fun u=>rankStep_transition_firstOrder S hS p hp u (d:ℝ) d.2 hsmall
  have hfg:∀u,|g u|≤U:=by
    intro u
    have ha:|(∫v,f (u,v) ∂K u)|≤rankStepBound S:=by
      rw [←Real.norm_eq_abs]
      have H:=norm_integral_le_of_norm_le_const (μ:=K u) (f:=fun v=>f (u,v)) (C:=rankStepBound S) (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact rankStepTest_bound S u v)
      simpa using H
    have H:=he u
    have hb:|g u|≤|(∫v,f (u,v) ∂K u)|+|(∫v,f (u,v) ∂K u)-g u|:=by
      rw [←abs_neg ((∫v,f (u,v) ∂K u)-g u),neg_sub]
      calc
        |g u|=|(∫v,f (u,v) ∂K u)+(g u-∫v,f (u,v) ∂K u)|:=by congr 1;ring
        _≤_:=abs_add_le _ _
    exact hb.trans (add_le_add ha H)
  exact asepFiniteRangeMarkedHistoryPairUniformError D ρ hρ hρ1 q (embeddedRate_nonneg p hp)
    (by unfold D q;rw [embeddedSupport_total];exact hpos) s d hd B hB f g
    (rankStepTest_jointMeasurable S) (measurable_const.mul ((rankDrift_measurable S p).comp (lineConfig_measurable.comp measurable_fst)))
    U C (add_nonneg hm hc) hc (fun z=>(rankStepTest_bound S z.1 z.2).trans (le_add_of_nonneg_right hc)) hfg he
#print axioms bulkGate_measurable
#print axioms rankDrift_measurable
#print axioms rankStep_history_firstOrder
end
end ASEP1D
