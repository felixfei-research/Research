import ASEP1DRankStepGeneratorExact
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def rankTaylorErrorConstant (S:Finset ℤ) (p:ℤ→ℝ):ℝ:=
  rankStepBound S*(8*(∑z∈S,p z))^2*actualPalmMarkedTaylorTailConstant (rankStepSupport S).card
theorem rankTaylorErrorConstant_nonneg (S:Finset ℤ) (p:ℤ→ℝ):0≤rankTaylorErrorConstant S p:=by
  unfold rankTaylorErrorConstant rankStepBound
  have h:=actualPalmMarkedTaylorTailConstantNonneg (rankStepSupport S).card
  positivity
theorem rankStep_transition_firstOrder (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (u:ASEPFiniteRangeMarkedState (embeddedSupport S))
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑z∈S,p z))*t≤1/2):
    |(∫v,rankStepTest S u v ∂asepFiniteRangeMarkedTransitionMeasure (embeddedSupport S) (embeddedRate p) (embeddedRate_nonneg p hp) t ht u)-t*rankDrift S p (lineConfig u.1)|≤rankTaylorErrorConstant S p*t^2:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let F:=rankStepObservable S u
  have hf:asepFiniteRangeMarkedSupport D (rankStepSupport S) F.1:=by
    intro η ξ c h;repeat rw [rankStepObservable_apply];exact rankStep_support S u η ξ c h
  have hs:(8*(∑z∈D,q z))*t≤1/2:=by unfold D q;rw [embeddedSupport_total];exact hsmall
  have H:=asepFiniteRangeMarkedFiniteSupportSemigroupTaylorError D q (embeddedRate_nonneg p hp)
    (rankStepSupport S).card (rankStepSupport S) (by omega) F hf t ht hs u
  dsimp only at H
  have h0:F.1 u=0:=by unfold F;rw [rankStepObservable_apply,rankStepTest_self,Complex.ofReal_zero]
  have hL:asepFiniteRangeMarkedLocalGeneratorLinear D q (fun z=>actualPalmBulkAffectedSites (rankStepSupport S) z) F.1 u=(rankDrift S p (lineConfig u.1):ℂ):=rankStep_generatorExact S hS p u
  rw [h0,hL,sub_zero,←asepFiniteRangeMarkedTransitionSupIntegral] at H
  change ‖(∫v,(rankStepObservable S u).1 v ∂asepFiniteRangeMarkedTransitionMeasure D q (embeddedRate_nonneg p hp) t ht u)-(t:ℂ)*(rankDrift S p (lineConfig u.1):ℂ)‖≤_ at H
  simp_rw [rankStepObservable_apply] at H
  rw [integral_complex_ofReal,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at H
  change _≤rankTaylorErrorConstant S p*t^2
  apply H.trans
  have hC:=actualPalmMarkedTaylorTailConstantNonneg (rankStepSupport S).card
  have hn:‖F‖≤rankStepBound S:=rankStepObservable_norm S u
  have he:(∑z∈D,q z)=∑z∈S,p z:=embeddedSupport_total S p
  rw [he]
  calc
    _≤rankStepBound S*((8*(∑z∈S,p z))*t)^2*actualPalmMarkedTaylorTailConstant (rankStepSupport S).card:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) hC
    _=_:=by unfold rankTaylorErrorConstant;ring
#print axioms rankTaylorErrorConstant_nonneg
#print axioms rankStep_transition_firstOrder
end
end ASEP1D
