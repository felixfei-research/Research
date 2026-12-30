import ASEP1DTagPhysicalScore
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualAmbientTagWeighted_compensation (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (i:{z:Site//z∈embeddedSupport S}) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hwL:|i.val.1|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    (∫a in B,actualTagArrowWeightedCount S i a s t (ambientArrowCoefficientAdapted S 0 i.val.1 F a) ∂pathLaw S ρ hρ hρ1 p hp)=
    (∫a in B,(∫v in (s:ℝ)..(t:ℝ),ambientArrowCoefficientAdapted S 0 i.val.1 F a v.toNNReal*actualTagArrowRateAt S p i a v.toNNReal) ∂pathLaw S ρ hρ hρ1 p hp):=by
  have hC0:0≤C:=(abs_nonneg (F default)).trans (hC default)
  have hreg:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→∃c,leftConstantAt (ambientArrowCoefficientAdapted S 0 i.val.1 F a) t c)∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→ambientArrowCoefficientAdapted S 0 i.val.1 F a v=ambientArrowCoefficientAdapted S 0 i.val.1 F a t):=by
    filter_upwards [ambientArrowCoefficientAdapted_exactAllAE S hS ρ hρ hρ1 p hp,ambientArrowCoefficient_locallyRegAE S hS ρ hρ hρ1 p hp 0 i.val.1 R L hR hL hwL F hF] with a he hreg
    have hfun:ambientArrowCoefficientAdapted S 0 i.val.1 F a=ambientArrowCoefficient S 0 i.val.1 F a:=funext fun t=>he t 0 i.val.1 F
    rw [hfun]
    exact ⟨fun t ht=>⟨_,hreg.1 t ht⟩,hreg.2⟩
  exact actualTagArrowWeighted_compensation S hS ρ hρ hρ1 p hp i s t hst B hB
    (ambientArrowCoefficientAdapted S 0 i.val.1 F) (ambientArrowCoefficientAdapted_measurable S 0 i.val.1 F hM)
    (ambientArrowCoefficientAdapted_jointMeasurable S 0 i.val.1 F hM)
    (2*C) (by positivity) (ambientArrowCoefficientAdapted_bound S 0 i.val.1 F C hC) hreg
#print axioms actualAmbientTagWeighted_compensation
end
end ASEP1D
