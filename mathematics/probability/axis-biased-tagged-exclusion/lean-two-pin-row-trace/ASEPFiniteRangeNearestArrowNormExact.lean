import ASEPFiniteRangeNearestGraphInclusion
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 500000

theorem asepFiniteRangeNearestArrowNormExact (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (q:Fin 4→ℝ) (D:Finset Site)
    (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hD:∀z∈D,z≠0) (hpos:0<∑i∈D,p i) (hqpos:0<∑i:Fin 4,q i)
    (a:(actualPalmCylinderGraph ρ q).topologicalClosure)
    (b:(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (he:a.1=b.1):
    ‖asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p hp hpos b‖=
      ‖actualPalmArrowGradientLinear ρ hρ hρ1 q hq hqpos a‖:=by
  have h1:‖actualPalmArrowGradientLinear ρ hρ hρ1 q hq hqpos a‖^2=2*actualPalmGraphEnergy a.1:=
    actualPalmArrowGradientClosedGraphExact ρ hρ hρ1 q hq hqpos a.1 a.2
  have h2:‖asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p hp hpos b‖^2=2*actualPalmGraphEnergy b.1:=
    asepFiniteRangeArrowGradientClosedGraphExact ρ hρ hρ1 D hD p hp hpos b.1 b.2
  rw [he] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h2.trans h1.symm)

#print axioms asepFiniteRangeNearestArrowNormExact
end
end ASEPTwoPin
