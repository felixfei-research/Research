import ASEPGenericLipschitzEnvelopeLimit
open Classical Finset BigOperators ENNReal Set Filter Topology MeasureTheory ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
local instance : MeasurableSpace ASEPBrownianVectorPath := borel _
local instance : BorelSpace ASEPBrownianVectorPath := ⟨rfl⟩
set_option maxHeartbeats 10000000
theorem asepFiniteRangeGeneratingSupportUnconditionalPhysicalJ1Weak (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset Site) (hS:∀z∈S,z≠0) (p:Site→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z)
    (hv:∃i,asepFiniteRangeRateMean S p i≠0)
    (hgen:AddSubgroup.closure ({z:Site|z∈S∧0<p z}:Set Site)=⊤):
    let D:=asepFiniteRangeSymmetricCarrier S
    let q:=asepFiniteRangeCarrierRate S p hp hpos
    ∃u v:ASEPFiniteRangeArrowL2 D,∃A B C:ℝ,
      let U:=asepFiniteRangeRawTagArrowField ρ D q.rate 0+u
      let Z:=asepFiniteRangeRawTagArrowField ρ D q.rate 1+v
      0<A∧0<C∧(∀a b:ℝ,(A*a+B*b)^2+(C*b)^2=‖(a:ℂ)•U+(b:ℂ)•Z‖^2)∧
      Tendsto (asepFiniteRangePhysicalJ1Law D ρ hρ hρ1 q.rate q.nonneg) atTop (𝓝 (asepBrownianJ1Law A B C)):=by
  intro D q
  obtain ⟨u,v,A,B,C,hA,hC,hGram,H⟩:=asepFiniteRangeGeneratingSupportPhysicalJ1BL ρ hρ hρ1 S hS p hp hpos hv hgen
  exact ⟨u,v,A,B,C,hA,hC,hGram,asepGenericProbabilityWeakFromBL atTop _ _ H⟩
#print axioms asepFiniteRangeGeneratingSupportUnconditionalPhysicalJ1Weak
end
end ASEPTwoPin
