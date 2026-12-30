import ASEP1DAmbientJumpWeightSum
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem ambientTransformedWeighted_data (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (b:ℤ) (i:{z:Site//z∈embeddedSupport S}) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:|i.val.1|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (φ:ℝ→ℝ) (hφ:Measurable φ) (hφB:∀x:ℝ,|x|≤2*C→|φ x|≤2*C):
    let g:=fun a v=>φ (ambientArrowCoefficientAdapted S b i.val.1 F a v)
    (∀v,@StronglyMeasurable _ _ _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) v) (fun a=>g a v))∧
    Measurable (Function.uncurry g)∧(∀a v,|g a v|≤2*C)∧
    (∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,
      (∀t:NNReal,0<t→∃r,leftConstantAt (g a) t r)∧
      (∀t:NNReal,∃r:NNReal,t<r∧∀v:NNReal,t≤v→v<r→g a v=g a t)):=by
  dsimp only
  refine ⟨fun v=>(hφ.comp (ambientArrowCoefficientAdapted_measurable S b i.val.1 F hM v).measurable).stronglyMeasurable,
    hφ.comp (ambientArrowCoefficientAdapted_jointMeasurable S b i.val.1 F hM),fun a v=>hφB _ (ambientArrowCoefficientAdapted_bound S b i.val.1 F C hC a v),?_⟩
  filter_upwards [ambientArrowCoefficientAdapted_exactAllAE S hS ρ hρ hρ1 p hp,ambientArrowCoefficient_locallyRegAE S hS ρ hρ hρ1 p hp b i.val.1 R L hR hL hZ F hF] with a he hreg
  constructor
  · intro t ht
    obtain ⟨l,hl,h⟩:=hreg.1 t ht
    refine ⟨φ (ambientArrowCoefficientBefore S b i.val.1 F a t),l,hl,fun v hv hvt=>?_⟩
    dsimp only
    rw [he v b i.val.1 F,h v hv hvt]
  · intro t
    obtain ⟨r,hr,h⟩:=hreg.2 t
    refine ⟨r,hr,fun v hv hvt=>?_⟩
    rw [he v b i.val.1 F,he t b i.val.1 F,h v hv hvt]
theorem ambientTransformedWeighted_integrable_compensation (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (b:ℤ) (i:{z:Site//z∈embeddedSupport S}) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:|i.val.1|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (hM:Measurable F) (C:ℝ) (hC:∀η,|F η|≤C)
    (φ:ℝ→ℝ) (hφ:Measurable φ) (hφB:∀x:ℝ,|x|≤2*C→|φ x|≤2*C)
    (s t:NNReal) (hst:s≤t)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S))) (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    let g:=fun a v=>φ (ambientArrowCoefficientAdapted S b i.val.1 F a v)
    Integrable (fun a=>relativeArrowWeightedCount S b i a s t (g a)) (pathLaw S ρ hρ hρ1 p hp)∧
    (∫a in B,relativeArrowWeightedCount S b i a s t (g a) ∂pathLaw S ρ hρ hρ1 p hp)=
    (∫a in B,(∫v in (s:ℝ)..(t:ℝ),g a v.toNNReal*relativeArrowRateAt S p b i a v.toNNReal) ∂pathLaw S ρ hρ hρ1 p hp):=by
  let g:=fun a v=>φ (ambientArrowCoefficientAdapted S b i.val.1 F a v)
  have hC0:0≤C:=(abs_nonneg (F default)).trans (hC default)
  obtain ⟨ha,hm,hB',hr⟩:=ambientTransformedWeighted_data S hS ρ hρ hρ1 p hp b i R L hR hL hZ F hF hM C hC φ hφ hφB
  refine ⟨?_,relativeArrowWeighted_compensation S hS ρ hρ hρ1 p hp hpos b i s t hst B hB g ha hm (2*C) (by positivity) hB' hr⟩
  by_cases hb:b=0
  · simp only [relativeArrowWeightedCount,hb,if_true]
    simpa [g,hb] using actualTagArrowWeightedCount_integrable S hS ρ hρ hρ1 p hp i s t hst g ha (2*C) (by positivity) hB' hr
  · simp only [relativeArrowWeightedCount,hb,if_false]
    exact actualRelativeBulkWeightedCount_integrable S hS ρ hρ hρ1 p hp hpos b i.val.1 hb (embeddedDirection_mem S i) s t hst g ha (2*C) (by positivity) hB' hr
#print axioms ambientTransformedWeighted_data
#print axioms ambientTransformedWeighted_integrable_compensation
end
end ASEP1D
