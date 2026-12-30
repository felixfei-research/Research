import ASEP1DRankCorrectedStepFirstOrder
import ASEP1DRankStepMeasurable
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
theorem rankCorrectedStep_jointMeasurable (S:Finset ℤ) (F:(Site→Bool)→ℝ) (hM:Measurable F):
    Measurable (fun q:ASEPFiniteRangeMarkedState (embeddedSupport S)×ASEPFiniteRangeMarkedState (embeddedSupport S)=>rankCorrectedStep S F q.1 q.2):=
  ((rankStepTest_jointMeasurable S).add (hM.comp (measurable_fst.comp measurable_snd))).sub (hM.comp (measurable_fst.comp measurable_fst))
def rankCorrectedTaylorConstant (S:Finset ℤ) (p:ℤ→ℝ) (V:Finset Site) (B:ℝ):ℝ:=
  (rankStepBound S+2*B)^2*(8*(∑z∈S,p z))^2*actualPalmMarkedTaylorTailConstant (rankStepSupport S∪V).card
theorem rankCorrectedTaylorConstant_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (V:Finset Site) (B:ℝ):
    0≤rankCorrectedTaylorConstant S p V B:=by
  unfold rankCorrectedTaylorConstant
  have H:=actualPalmMarkedTaylorTailConstantNonneg (rankStepSupport S∪V).card
  positivity
theorem rankCorrectedStep_square_history_firstOrder (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (F:(Site→Bool)→ℝ) (V:Finset Site) (hF:∀η ξ, (∀x∈V,η x=ξ x)→F η=F ξ)
    (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C) (hQ:Measurable (rankCorrectedCoefficient S p F V))
    (s d:NNReal) (hd:0<d) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s):
    |(∫a in B,(rankCorrectedStep S F (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s)
      (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (s+d)))^2 ∂pathLaw S ρ hρ hρ1 p hp)-
      ∫a in B,(d:ℝ)*rankCorrectedCoefficient S p F V (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s) ∂pathLaw S ρ hρ hρ1 p hp|
      ≤rankCorrectedTaylorConstant S p V C*(d:ℝ)^2:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let K:=asepFiniteRangeMarkedMarkovKernel D q (embeddedRate_nonneg p hp) (d:ℝ) d.2
  let f:=fun z:ASEPFiniteRangeMarkedState D×ASEPFiniteRangeMarkedState D=> (rankCorrectedStep S F z.1 z.2)^2
  let g:=fun u:ASEPFiniteRangeMarkedState D=>(d:ℝ)*rankCorrectedCoefficient S p F V u
  let E:=rankCorrectedTaylorConstant S p V C*(d:ℝ)^2
  let U:=(rankStepBound S+2*C)^2+E
  have hc:0≤E:=mul_nonneg (rankCorrectedTaylorConstant_nonneg S p V C) (sq_nonneg _)
  have hm:0≤(rankStepBound S+2*C)^2:=sq_nonneg _
  have he:∀u,|(∫v,f (u,v) ∂K u)-g u|≤E:=fun u=>rankCorrectedStep_square_transition_firstOrder S p hp F V hF C hC u (d:ℝ) d.2 hsmall
  have hfg:∀u,|g u|≤U:=by
    intro u
    have ha:|(∫v,f (u,v) ∂K u)|≤(rankStepBound S+2*C)^2:=by
      rw [←Real.norm_eq_abs]
      have H0:=norm_integral_le_of_norm_le_const (μ:=K u) (f:=fun v=>f (u,v)) (C:=(rankStepBound S+2*C)^2) (Eventually.of_forall fun v=>by
        rw [Real.norm_eq_abs];rw [abs_of_nonneg (sq_nonneg _)];have H:=rankCorrectedStep_bound S F C hC u v;exact sq_le_sq' ((neg_le_neg H).trans (neg_abs_le _)) ((le_abs_self _).trans H))
      simpa using H0
    have hb:|g u|≤|(∫v,f (u,v) ∂K u)|+|(∫v,f (u,v) ∂K u)-g u|:=by
      rw [←abs_neg ((∫v,f (u,v) ∂K u)-g u),neg_sub]
      calc
        |g u|=|(∫v,f (u,v) ∂K u)+(g u-∫v,f (u,v) ∂K u)|:=by congr 1;ring
        _≤_:=abs_add_le _ _
    exact hb.trans (add_le_add ha (he u))
  exact asepFiniteRangeMarkedHistoryPairUniformError D ρ hρ hρ1 q (embeddedRate_nonneg p hp)
    (by unfold D q;rw [embeddedSupport_total];exact hpos) s d hd B hB f g
    ((rankCorrectedStep_jointMeasurable S F hM).pow_const 2) (measurable_const.mul hQ)
    U E (add_nonneg hm hc) hc (fun z=>by
      rw [abs_of_nonneg (sq_nonneg _)];have H:=rankCorrectedStep_bound S F C hC z.1 z.2
      exact (sq_le_sq' ((neg_le_neg H).trans (neg_abs_le _)) ((le_abs_self _).trans H)).trans (le_add_of_nonneg_right hc)) hfg he
#print axioms rankCorrectedStep_jointMeasurable
#print axioms rankCorrectedTaylorConstant_nonneg
#print axioms rankCorrectedStep_square_history_firstOrder
end
end ASEP1D
