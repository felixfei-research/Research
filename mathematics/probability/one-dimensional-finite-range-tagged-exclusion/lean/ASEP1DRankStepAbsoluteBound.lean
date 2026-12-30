import ASEP1DRankStepHistory
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankStepAbs_support (S:Finset ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    asepFiniteRangeMarkedSupport (embeddedSupport S) (rankStepSupport S) (fun v=>((|rankStepTest S u v|:ℝ):ℂ)):=by
  intro η ξ c h
  have H:=rankStep_support S u η ξ c h
  exact congrArg (fun x:ℂ=>((|x.re|:ℝ):ℂ)) H
def rankStepAbsObservable (S:Finset ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):asepFiniteRangeMarkedSupClosure (embeddedSupport S):=
  ⟨asepFiniteRangeMarkedBoundedOf (embeddedSupport S) (fun v=>((|rankStepTest S u v|:ℝ):ℂ)) (rankStepBound S)
    (fun v=>by simpa [Complex.norm_real,Real.norm_eq_abs] using rankStepTest_bound S u v),
    (asepFiniteRangeMarkedSubmodule (embeddedSupport S)).le_topologicalClosure ⟨rankStepSupport S,rankStepAbs_support S u⟩⟩
theorem rankStepAbsObservable_apply (S:Finset ℤ) (u v:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    (rankStepAbsObservable S u).1 v=((|rankStepTest S u v|:ℝ):ℂ):=rfl
theorem rankStepAbsObservable_norm (S:Finset ℤ) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    ‖rankStepAbsObservable S u‖≤rankStepBound S:=by
  apply lp.norm_le_of_forall_le (by unfold rankStepBound;positivity)
  intro v
  change ‖(rankStepAbsObservable S u).1 v‖≤_
  rw [rankStepAbsObservable_apply]
  simpa [Complex.norm_real,Real.norm_eq_abs] using rankStepTest_bound S u v
def rankStepRateBound (S:Finset ℤ) (p:ℤ→ℝ):ℝ:=
  asepFiniteRangeFiniteArrowRate (embeddedSupport S) (embeddedRate p) (fun z=>actualPalmBulkAffectedSites (rankStepSupport S) z)*rankStepBound S
theorem rankStepRateBound_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z):0≤rankStepRateBound S p:=by
  unfold rankStepRateBound asepFiniteRangeFiniteArrowRate
  apply mul_nonneg
  · apply Finset.sum_nonneg;intro z _;exact mul_nonneg (embeddedRate_nonneg p hp z) (by positivity)
  · unfold rankStepBound;positivity
theorem rankStep_abs_transition_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (u:ASEPFiniteRangeMarkedState (embeddedSupport S))
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑z∈S,p z))*t≤1/2):
    |∫v,|rankStepTest S u v| ∂asepFiniteRangeMarkedTransitionMeasure (embeddedSupport S) (embeddedRate p) (embeddedRate_nonneg p hp) t ht u|≤
      t*rankStepRateBound S p+rankTaylorErrorConstant S p*t^2:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let F:=rankStepAbsObservable S u
  have hf:asepFiniteRangeMarkedSupport D (rankStepSupport S) F.1:=by
    intro η ξ c h;repeat rw [rankStepAbsObservable_apply];exact rankStepAbs_support S u η ξ c h
  have hs:(8*(∑z∈D,q z))*t≤1/2:=by unfold D q;rw [embeddedSupport_total];exact hsmall
  have H:=asepFiniteRangeMarkedFiniteSupportSemigroupTaylorError D q (embeddedRate_nonneg p hp)
    (rankStepSupport S).card (rankStepSupport S) (by omega) F hf t ht hs u
  dsimp only at H
  have h0:F.1 u=0:=by unfold F;rw [rankStepAbsObservable_apply,rankStepTest_self,abs_zero,Complex.ofReal_zero]
  rw [h0,sub_zero,←asepFiniteRangeMarkedTransitionSupIntegral] at H
  let L:=asepFiniteRangeMarkedLocalGeneratorLinear D q (fun z=>actualPalmBulkAffectedSites (rankStepSupport S) z) F.1 u
  have hL:‖L‖≤rankStepRateBound S p:=by
    change ‖asepFiniteRangeMarkedLocalGenerator D q (fun z=>actualPalmBulkAffectedSites (rankStepSupport S) z) F.1 u‖≤_
    rw [asepFiniteRangeMarkedLocalGenerator,h0,mul_zero,sub_zero]
    exact asepFiniteRangeMarkedArrowSumBound D q (embeddedRate_nonneg p hp) _ F.1 (rankStepBound S) (fun v=>by rw [rankStepAbsObservable_apply];simpa [Complex.norm_real,Real.norm_eq_abs] using rankStepTest_bound S u v) u
  have hE:‖F‖*((8*(∑z∈D,q z))*t)^2*actualPalmMarkedTaylorTailConstant (rankStepSupport S).card≤rankTaylorErrorConstant S p*t^2:=by
    have hC:=actualPalmMarkedTaylorTailConstantNonneg (rankStepSupport S).card
    have hn:=rankStepAbsObservable_norm S u
    rw [show (∑z∈D,q z)=∑z∈S,p z from embeddedSupport_total S p]
    calc
      _≤rankStepBound S*((8*(∑z∈S,p z))*t)^2*actualPalmMarkedTaylorTailConstant (rankStepSupport S).card:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) hC
      _=_:=by unfold rankTaylorErrorConstant;ring
  have H':‖(∫v,F.1 v ∂asepFiniteRangeMarkedTransitionMeasure D q (embeddedRate_nonneg p hp) t ht u)-(t:ℂ)*L‖≤rankTaylorErrorConstant S p*t^2:=H.trans hE
  have H'' : ‖∫v,F.1 v ∂asepFiniteRangeMarkedTransitionMeasure D q (embeddedRate_nonneg p hp) t ht u‖≤t*rankStepRateBound S p+rankTaylorErrorConstant S p*t^2:=by
    let A:ℂ:=∫v,F.1 v ∂asepFiniteRangeMarkedTransitionMeasure D q (embeddedRate_nonneg p hp) t ht u
    have he:A=(t:ℂ)*L+(A-(t:ℂ)*L):=by ring
    change ‖A‖≤_
    calc
      _≤‖(t:ℂ)*L‖+‖A-(t:ℂ)*L‖:=by simpa only [←he] using norm_add_le ((t:ℂ)*L) (A-(t:ℂ)*L)
      _≤_:=by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht];exact add_le_add (mul_le_mul_of_nonneg_left hL ht) H'
  dsimp [F] at H''
  simp_rw [rankStepAbsObservable_apply] at H''
  rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs] at H''
  exact H''
#print axioms rankStepAbs_support
#print axioms rankStepAbsObservable_apply
#print axioms rankStepAbsObservable_norm
#print axioms rankStepRateBound_nonneg
#print axioms rankStep_abs_transition_bound
end
end ASEP1D
