import ASEP1DRelativeBulkCountTransition
import ASEP1DRankStepTransition
import ASEPFiniteRangeMarkedHistoryPairUniformError
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem relativeBulkRate_measurable (p:ℤ→ℝ) (b w:ℤ):Measurable (relativeBulkRate p b w):=by
  unfold relativeBulkRate
  exact Measurable.ite ((bulkGate_measurable w b) (MeasurableSet.of_discrete (s:={true}))) measurable_const measurable_const
theorem relativeBulkCountTest_jointMeasurable (S:Finset ℤ) (b w:ℤ):
    Measurable (fun q:ASEPFiniteRangeMarkedState (embeddedSupport S)×ASEPFiniteRangeMarkedState (embeddedSupport S)=>relativeBulkCountTest S b w q.1 q.2):=by
  let T:=ASEPFiniteRangeMarkedState (embeddedSupport S)×ASEPFiniteRangeMarkedState (embeddedSupport S)
  unfold relativeBulkCountTest
  apply Measurable.ite _ measurable_const measurable_const
  apply MeasurableSet.inter
  · have he:{q:T|q.2.2=q.1.2}=⋂i:{z:Site//z∈embeddedSupport S},{q:T|q.2.2 i=q.1.2 i}:=by
      ext q;simp only [Set.mem_setOf_eq,Set.mem_iInter];exact ⟨fun h i=>congrFun h i,fun h=>funext h⟩
    change MeasurableSet {q:T|q.2.2=q.1.2}
    rw [he]
    apply MeasurableSet.iInter;intro i
    let f:T→ℕ×ℕ:=fun q=>(q.2.2 i,q.1.2 i)
    have hf:Measurable f:=((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)).prodMk ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))
    exact hf (MeasurableSet.of_discrete (s:={x:ℕ×ℕ|x.1=x.2}))
  · exact (bulkStepMatch_measurable w b).preimage ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
#print axioms relativeBulkRate_measurable
#print axioms relativeBulkCountTest_jointMeasurable
theorem relativeBulkCount_history_firstOrder (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b w:ℤ) (hb:b≠0) (hw:w∈S) (s d:NNReal) (hd:0<d) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s):
    |(∫a in B,relativeBulkCountTest S b w (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s)
      (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (s+d)) ∂pathLaw S ρ hρ hρ1 p hp)-
      ∫a in B,(d:ℝ)*relativeBulkRate p b w (envAt S a s) ∂pathLaw S ρ hρ hρ1 p hp|
      ≤relativeBulkTaylorConstant S p b w*(d:ℝ)^2:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let K:=asepFiniteRangeMarkedMarkovKernel D q (embeddedRate_nonneg p hp) (d:ℝ) d.2
  let f:=fun z:ASEPFiniteRangeMarkedState D×ASEPFiniteRangeMarkedState D=>relativeBulkCountTest S b w z.1 z.2
  let g:=fun u:ASEPFiniteRangeMarkedState D=>(d:ℝ)*relativeBulkRate p b w (lineConfig u.1)
  let C:=relativeBulkTaylorConstant S p b w*(d:ℝ)^2
  let U:=(1:ℝ)+C
  have hc:0≤C:=mul_nonneg (relativeBulkTaylorConstant_nonneg S p b w) (sq_nonneg _)
  have hm:0≤(1:ℝ):=by norm_num
  have he:∀u,|(∫v,f (u,v) ∂K u)-g u|≤C:=fun u=>relativeBulkCount_transition_firstOrder S hS p hp b w hb hw u (d:ℝ) d.2 hsmall
  have hfg:∀u,|g u|≤U:=by
    intro u
    have ha:|(∫v,f (u,v) ∂K u)|≤(1:ℝ):=by
      rw [←Real.norm_eq_abs]
      have H:=norm_integral_le_of_norm_le_const (μ:=K u) (f:=fun v=>f (u,v)) (C:=(1:ℝ)) (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact relativeBulkCountTest_bound S b w u v)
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
    (relativeBulkCountTest_jointMeasurable S b w) (measurable_const.mul ((relativeBulkRate_measurable p b w).comp (lineConfig_measurable.comp measurable_fst)))
    U C (add_nonneg hm hc) hc (fun z=>(relativeBulkCountTest_bound S b w z.1 z.2).trans (le_add_of_nonneg_right hc)) hfg he
#print axioms relativeBulkCount_history_firstOrder
end
end ASEP1D
