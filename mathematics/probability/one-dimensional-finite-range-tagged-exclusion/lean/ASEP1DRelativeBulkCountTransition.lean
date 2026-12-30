import ASEP1DRelativeBulkCountGenerator
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def relativeBulkTaylorConstant (S:Finset ℤ) (p:ℤ→ℝ) (a z:ℤ):ℝ:=
  (1:ℝ)*(8*(∑z∈S,p z))^2*actualPalmMarkedTaylorTailConstant (relativeBulkCountSupport a z).card
theorem relativeBulkTaylorConstant_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (a z:ℤ):0≤relativeBulkTaylorConstant S p a z:=by
  unfold relativeBulkTaylorConstant
  have h:=actualPalmMarkedTaylorTailConstantNonneg (relativeBulkCountSupport a z).card
  positivity
theorem relativeBulkCount_transition_firstOrder (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (a z:ℤ) (ha:a≠0) (hzS:z∈S) (u:ASEPFiniteRangeMarkedState (embeddedSupport S))
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑z∈S,p z))*t≤1/2):
    |(∫v,relativeBulkCountTest S a z u v ∂asepFiniteRangeMarkedTransitionMeasure (embeddedSupport S) (embeddedRate p) (embeddedRate_nonneg p hp) t ht u)-t*relativeBulkRate p a z (lineConfig u.1)|≤relativeBulkTaylorConstant S p a z*t^2:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let F:=relativeBulkCountObservable S a z u
  have hf:asepFiniteRangeMarkedSupport D (relativeBulkCountSupport a z) F.1:=by
    intro η ξ c h;repeat rw [relativeBulkCountObservable_apply];exact relativeBulkCountTest_support S a z u η ξ c h
  have hs:(8*(∑z∈D,q z))*t≤1/2:=by unfold D q;rw [embeddedSupport_total];exact hsmall
  have H:=asepFiniteRangeMarkedFiniteSupportSemigroupTaylorError D q (embeddedRate_nonneg p hp)
    (relativeBulkCountSupport a z).card (relativeBulkCountSupport a z) (by omega) F hf t ht hs u
  dsimp only at H
  have h0:F.1 u=0:=by unfold F;rw [relativeBulkCountObservable_apply,relativeBulkCountTest_self,Complex.ofReal_zero]
  have hL:asepFiniteRangeMarkedLocalGeneratorLinear D q (fun w=>actualPalmBulkAffectedSites (relativeBulkCountSupport a z) w) F.1 u=(relativeBulkRate p a z (lineConfig u.1):ℂ):=relativeBulkCount_generatorExact S hS p a z ha hzS u
  rw [h0,hL,sub_zero,←asepFiniteRangeMarkedTransitionSupIntegral] at H
  change ‖(∫v,(relativeBulkCountObservable S a z u).1 v ∂asepFiniteRangeMarkedTransitionMeasure D q (embeddedRate_nonneg p hp) t ht u)-(t:ℂ)*(relativeBulkRate p a z (lineConfig u.1):ℂ)‖≤_ at H
  simp_rw [relativeBulkCountObservable_apply] at H
  rw [integral_complex_ofReal,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at H
  change _≤relativeBulkTaylorConstant S p a z*t^2
  apply H.trans
  have hC:=actualPalmMarkedTaylorTailConstantNonneg (relativeBulkCountSupport a z).card
  have hn:‖F‖≤(1:ℝ):=relativeBulkCountObservable_norm S a z u
  have he:(∑z∈D,q z)=∑z∈S,p z:=embeddedSupport_total S p
  rw [he]
  calc
    _≤(1:ℝ)*((8*(∑z∈S,p z))*t)^2*actualPalmMarkedTaylorTailConstant (relativeBulkCountSupport a z).card:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) hC
    _=_:=by unfold relativeBulkTaylorConstant;ring
#print axioms relativeBulkTaylorConstant_nonneg
#print axioms relativeBulkCount_transition_firstOrder
end
end ASEP1D
