import ASEP1DRankStepSquareTransition
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem tagDirectionDrift_measurable (z:ℤ):Measurable (tagDirectionDrift z):=by
  unfold tagDirectionDrift
  exact Measurable.ite ((measurable_pi_apply (squeeze z):Measurable (fun η:ℤ→Bool=>η (squeeze z))) (MeasurableSet.of_discrete (s:={false}))) (Measurable.of_discrete.comp (relTagRank_measurable z)) measurable_const
theorem rankSquareCoefficient_measurable (S:Finset ℤ) (p:ℤ→ℝ):Measurable (rankSquareCoefficient S p):=by
  unfold rankSquareCoefficient
  apply Finset.measurable_sum;intro z _
  apply measurable_const.mul
  apply Measurable.add ((tagDirectionDrift_measurable z).pow_const 2)
  apply Finset.measurable_sum;intro a _
  exact Measurable.ite ((bulkGate_measurable z a) (MeasurableSet.of_discrete (s:={true}))) measurable_const measurable_const
theorem rankStep_square_history_firstOrder (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s d:NNReal) (hd:0<d) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s):
    |(∫a in B,(rankStepTest S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s)
      (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (s+d)))^2 ∂pathLaw S ρ hρ hρ1 p hp)-
      ∫a in B,(d:ℝ)*rankSquareCoefficient S p (envAt S a s) ∂pathLaw S ρ hρ hρ1 p hp|
      ≤rankSquareTaylorErrorConstant S p*(d:ℝ)^2:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let K:=asepFiniteRangeMarkedMarkovKernel D q (embeddedRate_nonneg p hp) (d:ℝ) d.2
  let f:=fun z:ASEPFiniteRangeMarkedState D×ASEPFiniteRangeMarkedState D=> (rankStepTest S z.1 z.2)^2
  let g:=fun u:ASEPFiniteRangeMarkedState D=>(d:ℝ)*rankSquareCoefficient S p (lineConfig u.1)
  let C:=rankSquareTaylorErrorConstant S p*(d:ℝ)^2
  let U:=(rankStepBound S)^2+C
  have hc:0≤C:=mul_nonneg (rankSquareTaylorErrorConstant_nonneg S p) (sq_nonneg _)
  have hm:0≤(rankStepBound S)^2:=sq_nonneg _
  have he:∀u,|(∫v,f (u,v) ∂K u)-g u|≤C:=fun u=>rankStep_square_transition_firstOrder S hS p hp u (d:ℝ) d.2 hsmall
  have hfg:∀u,|g u|≤U:=by
    intro u
    have ha:|(∫v,f (u,v) ∂K u)|≤(rankStepBound S)^2:=by
      rw [←Real.norm_eq_abs]
      have H:=norm_integral_le_of_norm_le_const (μ:=K u) (f:=fun v=>f (u,v)) (C:=(rankStepBound S)^2) (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];rw [abs_of_nonneg (sq_nonneg _)];have H:=rankStepTest_bound S u v;exact sq_le_sq' ((neg_le_neg H).trans (neg_abs_le _)) ((le_abs_self _).trans H))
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
    ((rankStepTest_jointMeasurable S).pow_const 2) (measurable_const.mul ((rankSquareCoefficient_measurable S p).comp (lineConfig_measurable.comp measurable_fst)))
    U C (add_nonneg hm hc) hc (fun z=>by
      rw [abs_of_nonneg (sq_nonneg _)];have H:=rankStepTest_bound S z.1 z.2
      exact (sq_le_sq' ((neg_le_neg H).trans (neg_abs_le _)) ((le_abs_self _).trans H)).trans (le_add_of_nonneg_right hc)) hfg he
#print axioms tagDirectionDrift_measurable
#print axioms rankSquareCoefficient_measurable
#print axioms rankStep_square_history_firstOrder
end
end ASEP1D
