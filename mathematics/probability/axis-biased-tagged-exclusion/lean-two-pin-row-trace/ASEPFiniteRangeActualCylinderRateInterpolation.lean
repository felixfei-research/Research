import ASEPFiniteRangeActualFullDualSectorPairing
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section

theorem asepFiniteRangeActualCylinderRateInterpolation (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p q r t:Site→ℝ)
    (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hr:∀i,0≤r i) (ht:∀i,0≤t i)
    (hpos:0<∑i∈D,p i) (hqpos:0<∑i∈D,q i) (hrpos:0<∑i∈D,r i) (htpos:0<∑i∈D,t i)
    (δ:ℝ) (hRate:t=fun z=>p z+δ*(q z-r z))
    (g:asepFiniteRangeCommonCylinderCore):
    asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD t ht htpos g=
      asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD p hp hpos g+
        (δ:ℂ) • (asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD q hq hqpos g-
          asepFiniteRangeCommonCylinderGenerator ρ hρ hρ1 D hD r hr hrpos g):=by
  obtain ⟨V,hV⟩:=g.2
  rw [asepFiniteRangeCommonCylinderGeneratorExact ρ hρ hρ1 D hD t ht htpos g V hV,
    asepFiniteRangeCommonCylinderGeneratorExact ρ hρ hρ1 D hD p hp hpos g V hV,
    asepFiniteRangeCommonCylinderGeneratorExact ρ hρ hρ1 D hD q hq hqpos g V hV,
    asepFiniteRangeCommonCylinderGeneratorExact ρ hρ hρ1 D hD r hr hrpos g V hV]
  rw [hRate]
  have he:(fun z:Site=>p z+δ*(q z-r z))=p+(fun z=>δ*q z)+(fun z=>-δ*r z):=by funext z; simp only [Pi.add_apply];ring
  rw [he,asepFiniteRangeCylinderLpRateAdd,asepFiniteRangeCylinderLpRateAdd,
    asepFiniteRangeCylinderLpRateSmul,asepFiniteRangeCylinderLpRateSmul]
  rw [smul_sub,Complex.ofReal_neg,neg_smul]
  abel

#print axioms asepFiniteRangeActualCylinderRateInterpolation
end
end ASEPTwoPin
