import ASEPFiniteRangeNearestArrowNormExact
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 500000

theorem asepFiniteRangeNearestArrowCauchy (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (q:Fin 4→ℝ) (D:Finset Site)
    (hp:∀i,0≤p i) (hq:∀i,0≤q i) (hD:∀z∈D,z≠0) (hpos:0<∑i∈D,p i) (hqpos:0<∑i:Fin 4,q i)
    (a:ℕ→(actualPalmCylinderGraph ρ q).topologicalClosure)
    (b:ℕ→(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (he:∀n,(a n).1=(b n).1)
    (hC:CauchySeq (fun n=>actualPalmArrowGradientLinear ρ hρ hρ1 q hq hqpos (a n))):
    CauchySeq (fun n=>asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p hp hpos (b n)):=by
  rw [Metric.cauchySeq_iff] at hC ⊢
  intro ε hε
  obtain ⟨N,hN⟩:=hC ε hε
  refine ⟨N,fun n hn m hm=>?_⟩
  have H:=hN n hn m hm
  rw [dist_eq_norm,←map_sub] at H ⊢
  have hh:(a n-a m).1=(b n-b m).1:=by change (a n).1-(a m).1=(b n).1-(b m).1;rw [he,he]
  rw [asepFiniteRangeNearestArrowNormExact ρ hρ hρ1 p q D hp hq hD hpos hqpos (a n-a m) (b n-b m) hh]
  exact H

#print axioms asepFiniteRangeNearestArrowCauchy
end
end ASEPTwoPin
