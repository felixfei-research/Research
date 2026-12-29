import ASEPFiniteRangeActualConditionalAnalyticKVOneSided
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 3000000

theorem asepFiniteRangeActualL2SourceRiesz (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (f:GlobalCloudL2) (C:ℝ) (hC:0≤C)
    (h:∀g:asepFiniteRangeCommonCylinderCore, ‖inner ℂ f g.1‖≤C*‖asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g‖):
    ∃b:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos,
      ‖b‖≤C ∧ ∀g:asepFiniteRangeCommonCylinderCore, inner ℂ f g.1=
        inner ℂ b.1 (asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos g):=by
  let G:=asepFiniteRangeCommonCylinderGradient ρ hρ hρ1 D hD p hp hpos
  obtain ⟨v,hv,hvEq⟩:=actualLinearMapEnergyDualRiesz G ((innerSL ℂ f).toLinearMap.comp asepFiniteRangeCommonCylinderCore.subtype) C hC h
  have hv' : v∈asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos:=by
    rw [←asepFiniteRangeCommonCylinderEnergyDense ρ hρ hρ1 D hD p hp hpos]
    exact hv
  exact ⟨⟨v,hv'⟩,asepEnergyRieszBound G v hv C hC (fun g=>by rw [hvEq];exact h g),fun g=>(hvEq g).symm⟩

#print axioms asepFiniteRangeActualL2SourceRiesz
end
end ASEPTwoPin
