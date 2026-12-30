import ASEP1DAmbientCylinderJumpSum
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
def relativeArrowWeightedCount (S:Finset ℤ) (b:ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (s t:NNReal) (g:NNReal→ℝ):ℝ:=
  if b=0 then actualTagArrowWeightedCount S i a s t g else actualRelativeBulkWeightedCount S b i.val.1 a s t g
def relativeArrowRateAt (S:Finset ℤ) (p:ℤ→ℝ) (b:ℤ) (i:{z:Site//z∈embeddedSupport S}) (a:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)) (t:NNReal):ℝ:=
  if b=0 then actualTagArrowRateAt S p i a t else actualRelativeBulkRateAt S p b i.val.1 a t
theorem embeddedDirection_mem (S:Finset ℤ) (i:{z:Site//z∈embeddedSupport S}):i.val.1∈S:=by
  obtain ⟨z,hz,he⟩:=Finset.mem_map.mp i.2
  rw [←he];exact hz
theorem relativeArrowWeighted_compensation (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b:ℤ) (i:{z:Site//z∈embeddedSupport S}) (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B)
    (g:ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)→NNReal→ℝ)
    (hg:∀v,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) v) (fun a=>g a v))
    (hgM:Measurable (Function.uncurry g)) (C:ℝ) (hC:0≤C) (hgC:∀a v,|g a v|≤C)
    (hGreg:∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→∃r,leftConstantAt (g a) t r)∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→g a v=g a t)):
    (∫a in B,relativeArrowWeightedCount S b i a s t (g a) ∂pathLaw S ρ hρ hρ1 p hp)=
    (∫a in B,(∫v in (s:ℝ)..(t:ℝ),g a v.toNNReal*relativeArrowRateAt S p b i a v.toNNReal) ∂pathLaw S ρ hρ hρ1 p hp):=by
  by_cases hb:b=0
  · simp only [relativeArrowWeightedCount,relativeArrowRateAt,hb,if_true]
    exact actualTagArrowWeighted_compensation S hS ρ hρ hρ1 p hp i s t hst B hB g hg hgM C hC hgC hGreg
  · simp only [relativeArrowWeightedCount,relativeArrowRateAt,hb,if_false]
    exact actualRelativeBulkWeighted_compensation S hS ρ hρ hρ1 p hp hpos b i.val.1 hb (embeddedDirection_mem S i) s t hst B hB g hg hgM C hC hgC hGreg
#print axioms embeddedDirection_mem
#print axioms relativeArrowWeighted_compensation
end
end ASEP1D
