import ASEP1DActualLabCoefficientRegularity
import ASEP1DTagPhysicalScore
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem labArrowCoefficient_bound (S:Finset ℤ) (b w:ℤ) (F:(ℤ→Bool)→ℝ) (C:ℝ) (hC:∀η,|F η|≤C) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):
    |labArrowCoefficient S b w F a t|≤2*C:=(abs_sub _ _).trans (by linarith [hC (ordinaryJump (actualLabOccupation S a t) (tagPosition S a t+b) (tagPosition S a t+b+w)),hC (actualLabOccupation S a t)])
theorem actualLabBulkWeighted_compensation (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b w R L:ℤ) (hb:b≠0) (hw:w∈S) (hR:0≤R) (hL:0≤L) (hwL:|w|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:labPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    (∫a in B,actualRelativeBulkWeightedCount S b w a s t (labArrowCoefficient S b w F a) ∂pathLaw S ρ hρ hρ1 p hp)=
    (∫a in B,(∫v in (s:ℝ)..(t:ℝ),labArrowCoefficient S b w F a v.toNNReal*actualRelativeBulkRateAt S p b w a v.toNNReal) ∂pathLaw S ρ hρ hρ1 p hp):=by
  have hC0:0≤C:=(abs_nonneg (F default)).trans (hC default)
  have hreg:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→∃c,leftConstantAt (labArrowCoefficient S b w F a) t c)∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→labArrowCoefficient S b w F a v=labArrowCoefficient S b w F a t):=by
    filter_upwards [labArrowCoefficient_locallyRegAE S hS ρ hρ hρ1 p hp b w R hR F hF] with a hreg
    exact ⟨fun t ht=>⟨_,hreg.1 t ht⟩,hreg.2⟩
  exact actualRelativeBulkWeighted_compensation S hS ρ hρ hρ1 p hp hpos b w hb hw s t hst B hB
    (labArrowCoefficient S b w F) (labArrowCoefficient_adapted S b w F hM)
    (labArrowCoefficient_jointMeasurable S b w F hM)
    (2*C) (by positivity) (labArrowCoefficient_bound S b w F C hC) hreg
#print axioms labArrowCoefficient_bound
#print axioms actualLabBulkWeighted_compensation
end
end ASEP1D
