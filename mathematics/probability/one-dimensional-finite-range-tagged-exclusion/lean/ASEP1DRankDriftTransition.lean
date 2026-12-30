import ASEP1DRankDriftCylinder
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def rankDriftTaylorConstant (S:Finset ℤ) (p:ℤ→ℝ):ℝ:=
  rankDriftBound S p*(8*(∑z∈S,p z))^2*actualPalmMarkedTaylorTailConstant (rankDriftSupport S).card
def rankDriftRateConstant (S:Finset ℤ) (p:ℤ→ℝ):ℝ:=
  2*asepFiniteRangeFiniteArrowRate (embeddedSupport S) (embeddedRate p) (fun z=>actualPalmBulkAffectedSites (rankDriftSupport S) z)*rankDriftBound S p
theorem rankDriftTaylorConstant_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z):0≤rankDriftTaylorConstant S p:=by
  unfold rankDriftTaylorConstant
  exact mul_nonneg (mul_nonneg (rankDriftBound_nonneg S p hp) (sq_nonneg _)) (actualPalmMarkedTaylorTailConstantNonneg _)
theorem rankDriftRateConstant_nonneg (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z):0≤rankDriftRateConstant S p:=by
  unfold rankDriftRateConstant asepFiniteRangeFiniteArrowRate
  apply mul_nonneg _ (rankDriftBound_nonneg S p hp)
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg;intro z _;exact mul_nonneg (embeddedRate_nonneg p hp z) (by positivity)
theorem rankDrift_transition_change_bound (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (u:ASEPFiniteRangeMarkedState (embeddedSupport S))
    (t:ℝ) (ht:0≤t) (hsmall:(8*(∑z∈S,p z))*t≤1/2):
    |(∫v,rankDrift S p (lineConfig v.1) ∂asepFiniteRangeMarkedTransitionMeasure (embeddedSupport S) (embeddedRate p) (embeddedRate_nonneg p hp) t ht u)-
        rankDrift S p (lineConfig u.1)|≤t*rankDriftRateConstant S p+rankDriftTaylorConstant S p*t^2:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let V:=rankDriftSupport S
  let F:=rankDriftObservable S p hp
  let R:=asepFiniteRangeFiniteArrowRate D q (fun z=>actualPalmBulkAffectedSites V z)
  have hR:0≤R:=by unfold R asepFiniteRangeFiniteArrowRate;apply Finset.sum_nonneg;intro z _;exact mul_nonneg (embeddedRate_nonneg p hp z) (by positivity)
  have hf:asepFiniteRangeMarkedSupport D V F.1:=by
    intro η ξ c h;repeat rw [rankDriftObservable_apply];exact congrArg Complex.ofReal (rankDrift_support S p η ξ h)
  have hs:(8*(∑z∈D,q z))*t≤1/2:=by unfold D q;rw [embeddedSupport_total];exact hsmall
  have H:=asepFiniteRangeMarkedFiniteSupportSemigroupTaylorError D q (embeddedRate_nonneg p hp)
    V.card V (by omega) F hf t ht hs u
  dsimp only at H
  rw [←asepFiniteRangeMarkedTransitionSupIntegral] at H
  let L:=asepFiniteRangeMarkedLocalGeneratorLinear D q (fun z=>actualPalmBulkAffectedSites V z) F.1 u
  have hB:∀v,‖F.1 v‖≤rankDriftBound S p:=fun v=>by rw [rankDriftObservable_apply];simpa [Complex.norm_real,Real.norm_eq_abs] using rankDrift_bound S p hp (lineConfig v.1)
  have hL:‖L‖≤rankDriftRateConstant S p:=by
    change ‖asepFiniteRangeMarkedLocalGenerator D q (fun z=>actualPalmBulkAffectedSites V z) F.1 u‖≤_
    unfold asepFiniteRangeMarkedLocalGenerator
    calc
      _≤‖asepFiniteRangeMarkedArrowSum D q (fun z=>actualPalmBulkAffectedSites V z) F.1 u‖+‖(R:ℂ)*F.1 u‖:=norm_sub_le _ _
      _≤R*rankDriftBound S p+R*rankDriftBound S p:=by
        apply add_le_add
        · exact asepFiniteRangeMarkedArrowSumBound D q (embeddedRate_nonneg p hp) _ F.1 _ hB u
        · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hR];exact mul_le_mul_of_nonneg_left (hB u) hR
      _=_:=by unfold rankDriftRateConstant R V D q;ring
  have hE:‖F‖*((8*(∑z∈D,q z))*t)^2*actualPalmMarkedTaylorTailConstant V.card≤rankDriftTaylorConstant S p*t^2:=by
    have hC:=actualPalmMarkedTaylorTailConstantNonneg V.card
    have hn:=rankDriftObservable_norm S p hp
    rw [show (∑z∈D,q z)=∑z∈S,p z from embeddedSupport_total S p]
    calc
      _≤rankDriftBound S p*((8*(∑z∈S,p z))*t)^2*actualPalmMarkedTaylorTailConstant V.card:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) hC
      _=_:=by unfold rankDriftTaylorConstant V;ring
  let A:ℂ:=(∫v,F.1 v ∂asepFiniteRangeMarkedTransitionMeasure D q (embeddedRate_nonneg p hp) t ht u)-F.1 u
  have H':‖A-(t:ℂ)*L‖≤rankDriftTaylorConstant S p*t^2:=H.trans hE
  have H'':‖A‖≤t*rankDriftRateConstant S p+rankDriftTaylorConstant S p*t^2:=by
    have he:A=(t:ℂ)*L+(A-(t:ℂ)*L):=by ring
    calc
      _≤‖(t:ℂ)*L‖+‖A-(t:ℂ)*L‖:=by simpa only [←he] using norm_add_le ((t:ℂ)*L) (A-(t:ℂ)*L)
      _≤_:=by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht];exact add_le_add (mul_le_mul_of_nonneg_left hL ht) H'
  dsimp [A,F] at H''
  simp_rw [rankDriftObservable_apply] at H''
  rw [integral_complex_ofReal,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at H''
  exact H''
#print axioms rankDriftTaylorConstant_nonneg
#print axioms rankDriftRateConstant_nonneg
#print axioms rankDrift_transition_change_bound
end
end ASEP1D
