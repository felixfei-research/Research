import ASEP1DRankCorrectedStepTaylor
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 5000000
def rankCorrectedCoefficient (S:Finset ℤ) (p:ℤ→ℝ) (F:(Site→Bool)→ℝ) (V:Finset Site) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):ℝ:=
  ∑z∈embeddedSupport S,embeddedRate p z*((∑x∈actualPalmBulkAffectedSites (rankStepSupport S∪V) z,
    (rankCorrectedStep S F u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (z,some x) u))^2)+
    (rankCorrectedStep S F u (asepFiniteRangeMarkedArrowUpdate (embeddedSupport S) (z,none) u))^2)
theorem rankCorrectedStep_square_generatorExact (S:Finset ℤ) (p:ℤ→ℝ) (F:(Site→Bool)→ℝ) (V:Finset Site)
    (hF:∀η ξ, (∀x∈V,η x=ξ x)→F η=F ξ) (B:ℝ) (hB:∀η,|F η|≤B) (u:ASEPFiniteRangeMarkedState (embeddedSupport S)):
    asepFiniteRangeMarkedLocalGeneratorLinear (embeddedSupport S) (embeddedRate p)
      (fun z=>actualPalmBulkAffectedSites (rankStepSupport S∪V) z) (rankCorrectedStepSquareObservable S F V hF B hB u).1 u=
      (rankCorrectedCoefficient S p F V u:ℂ):=by
  change asepFiniteRangeMarkedLocalGenerator (embeddedSupport S) (embeddedRate p)
    (fun z=>actualPalmBulkAffectedSites (rankStepSupport S∪V) z) (rankCorrectedStepSquareObservable S F V hF B hB u).1 u=_
  unfold asepFiniteRangeMarkedLocalGenerator asepFiniteRangeMarkedArrowSum rankCorrectedCoefficient
  have h0:rankCorrectedStep S F u u=0:=by unfold rankCorrectedStep;rw [rankStepTest_self];ring
  simp only [rankCorrectedStepSquareObservable,asepFiniteRangeMarkedBoundedOf,h0,zero_pow (by norm_num:2≠0),Complex.ofReal_zero,sub_zero]
  push_cast
  simp
theorem rankCorrectedStep_square_transition_firstOrder (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (F:(Site→Bool)→ℝ) (V:Finset Site) (hF:∀η ξ, (∀x∈V,η x=ξ x)→F η=F ξ) (B:ℝ) (hB:∀η,|F η|≤B)
    (u:ASEPFiniteRangeMarkedState (embeddedSupport S)) (t:ℝ) (ht:0≤t) (hsmall:(8*(∑z∈S,p z))*t≤1/2):
    |(∫v,(rankCorrectedStep S F u v)^2 ∂asepFiniteRangeMarkedTransitionMeasure (embeddedSupport S) (embeddedRate p) (embeddedRate_nonneg p hp) t ht u)-t*rankCorrectedCoefficient S p F V u|≤
      (rankStepBound S+2*B)^2*(8*(∑z∈S,p z))^2*actualPalmMarkedTaylorTailConstant (rankStepSupport S∪V).card*t^2:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let W:=rankStepSupport S∪V
  let G:=rankCorrectedStepSquareObservable S F V hF B hB u
  have hf:asepFiniteRangeMarkedSupport D W G.1:=rankCorrectedStep_support S F V hF u
  have hs:(8*(∑z∈D,q z))*t≤1/2:=by unfold D q;rw [embeddedSupport_total];exact hsmall
  have H:=asepFiniteRangeMarkedFiniteSupportSemigroupTaylorError D q (embeddedRate_nonneg p hp) W.card W (by omega) G hf t ht hs u
  dsimp only at H
  have h0:G.1 u=0:=by change (((rankCorrectedStep S F u u)^2:ℝ):ℂ)=0;unfold rankCorrectedStep;rw [rankStepTest_self];simp
  have hL:=rankCorrectedStep_square_generatorExact S p F V hF B hB u
  change asepFiniteRangeMarkedLocalGeneratorLinear D q (fun z=>actualPalmBulkAffectedSites W z) G.1 u=_ at hL
  rw [h0,hL,sub_zero,←asepFiniteRangeMarkedTransitionSupIntegral] at H
  change ‖(∫v,(((rankCorrectedStep S F u v)^2:ℝ):ℂ) ∂asepFiniteRangeMarkedTransitionMeasure D q (embeddedRate_nonneg p hp) t ht u)-(t:ℂ)*(rankCorrectedCoefficient S p F V u:ℂ)‖≤_ at H
  rw [integral_complex_ofReal,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at H
  apply H.trans
  have hC:=actualPalmMarkedTaylorTailConstantNonneg W.card
  have hn:‖G‖≤(rankStepBound S+2*B)^2:=by
    apply lp.norm_le_of_forall_le (sq_nonneg _)
    intro v
    change ‖(((rankCorrectedStep S F u v)^2:ℝ):ℂ)‖≤_
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have H:=rankCorrectedStep_bound S F B hB u v
    exact sq_le_sq' ((neg_le_neg H).trans (neg_abs_le _)) ((le_abs_self _).trans H)
  have he:(∑z∈D,q z)=∑z∈S,p z:=embeddedSupport_total S p
  rw [he]
  calc
    _≤(rankStepBound S+2*B)^2*((8*(∑z∈S,p z))*t)^2*actualPalmMarkedTaylorTailConstant W.card:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (sq_nonneg _)) hC
    _=_:=by unfold W;ring
#print axioms rankCorrectedStep_square_generatorExact
#print axioms rankCorrectedStep_square_transition_firstOrder
end
end ASEP1D
