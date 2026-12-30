import ASEP1DHistoryPairNonnegativeBound
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankStep_abs_history_bound (S:Finset ℤ) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (s d:NNReal) (hd:0<d) (hsmall:(8*(∑z∈S,p z))*(d:ℝ)≤1/2)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:B∈asepFiniteRangeMarkedPastEvents (embeddedSupport S) s):
    (∫a in B,|rankStepTest S (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a s)
      (asepFiniteRangeMarkedJointRegularization (embeddedSupport S) a (s+d))| ∂pathLaw S ρ hρ hρ1 p hp)≤
      ((d:ℝ)*rankStepRateBound S p+rankTaylorErrorConstant S p*(d:ℝ)^2)*(pathLaw S ρ hρ hρ1 p hp).real B:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let f:=fun z:ASEPFiniteRangeMarkedState D×ASEPFiniteRangeMarkedState D=>|rankStepTest S z.1 z.2|
  let C:=(d:ℝ)*rankStepRateBound S p+rankTaylorErrorConstant S p*(d:ℝ)^2
  have hC:0≤C:=add_nonneg (mul_nonneg d.2 (rankStepRateBound_nonneg S p hp)) (mul_nonneg (rankTaylorErrorConstant_nonneg S p) (sq_nonneg _))
  have hm:0≤rankStepBound S:=by unfold rankStepBound;positivity
  have H:=asepFiniteRangeMarkedHistoryPairNonnegativeBound D ρ hρ hρ1 q (embeddedRate_nonneg p hp)
    (by unfold D q;rw [embeddedSupport_total];exact hpos) s d hd B hB f (fun _=>C)
    (continuous_abs.measurable.comp (rankStepTest_jointMeasurable S)) measurable_const (rankStepBound S+C)
    (fun z=>⟨abs_nonneg _,(rankStepTest_bound S z.1 z.2).trans (le_add_of_nonneg_right hC)⟩)
    (fun u=>⟨hC,le_add_of_nonneg_left hm⟩)
    (fun u=>(le_abs_self _).trans (rankStep_abs_transition_bound S p hp u (d:ℝ) d.2 hsmall))
  rw [setIntegral_const,smul_eq_mul,mul_comm] at H
  exact H
#print axioms rankStep_abs_history_bound
end
end ASEP1D
