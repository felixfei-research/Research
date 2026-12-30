import ASEP1DActualLabBulkWeighted
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualLabTagWeighted_compensation (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (i:{z:Site//z∈embeddedSupport S}) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hwL:|i.val.1|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    (∫a in B,actualTagArrowWeightedCount S i a s t (labArrowCoefficient S 0 i.val.1 F a) ∂pathLaw S ρ hρ hρ1 p hp)=
    (∫a in B,(∫v in (s:ℝ)..(t:ℝ),labArrowCoefficient S 0 i.val.1 F a v.toNNReal*actualTagArrowRateAt S p i a v.toNNReal) ∂pathLaw S ρ hρ hρ1 p hp):=by
  have hC0:0≤C:=(abs_nonneg (F default)).trans (hC default)
  have hreg:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→∃c,leftConstantAt (labArrowCoefficient S 0 i.val.1 F a) t c)∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→labArrowCoefficient S 0 i.val.1 F a v=labArrowCoefficient S 0 i.val.1 F a t):=by
    filter_upwards [labArrowCoefficient_locallyRegAE S hS ρ hρ hρ1 p hp 0 i.val.1 R hR F hF] with a hreg
    exact ⟨fun t ht=>⟨_,hreg.1 t ht⟩,hreg.2⟩
  exact actualTagArrowWeighted_compensation S hS ρ hρ hρ1 p hp i s t hst B hB
    (labArrowCoefficient S 0 i.val.1 F) (labArrowCoefficient_adapted S 0 i.val.1 F hM)
    (labArrowCoefficient_jointMeasurable S 0 i.val.1 F hM)
    (2*C) (by positivity) (labArrowCoefficient_bound S 0 i.val.1 F C hC) hreg
#print axioms actualLabTagWeighted_compensation
end
end ASEP1D
