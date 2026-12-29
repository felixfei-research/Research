import ASEPFiniteRangeNearestArrowCauchy
import ASEPFiniteRangeActualEnergyTransportGraph
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000
theorem asepFiniteRangeGenericReferenceEnergyStrong (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p t:Site→ℝ)
    (hp:∀i,0≤p i) (ht:∀i,0≤t i) (hpos:0<∑i∈D,p i) (htpos:0<∑i∈D,t i)
    (q:Fin 4→ℝ) (hq:∀i,0≤q i) (hqpos:0<∑i:Fin 4,q i)
    (S:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos→L[ℂ]
       asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (hS:∀f,S (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD t ht htpos f)=
      asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos f)
    (a:ℕ→(asepFiniteRangeCylinderGraph ρ D t).topologicalClosure)
    (b:ℕ→(actualPalmCylinderGraph ρ q).topologicalClosure)
    (c:ℕ→(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (he:∀n,(b n).1=(a n).1)
    (hc:∀n,(a n).1.1=(c n).1.1)
    (hC:CauchySeq (fun n=>actualPalmArrowGradientLinear ρ hρ hρ1 q hq hqpos (b n))):
    ∃u:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos,
      Tendsto (fun n=>asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD t ht htpos (a n)) atTop (𝓝 u)∧
      Tendsto (fun n=>asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p hp hpos (c n)) atTop (𝓝 (S u)):=by
  have HC:=asepFiniteRangeNearestArrowCauchy ρ hρ hρ1 t q D ht hq hD htpos hqpos b a he hC
  haveI:CompleteSpace (asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos):=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨u,hu⟩:=cauchySeq_tendsto_of_complete HC
  refine ⟨u,hu,?_⟩
  have H: Tendsto (fun n=>S (asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD t ht htpos (a n))) atTop (𝓝 (S u)):=
    (S.continuous.tendsto _).comp hu
  apply H.congr
  intro n
  apply Subtype.ext
  apply lp.ext
  funext e
  rw [asepFiniteRangeActualEnergyTransportGraph ρ hρ hρ1 D D hD hD t p ht hp htpos hpos S hS (a n) e,hc n]
  rfl

#print axioms asepFiniteRangeGenericReferenceEnergyStrong
end
end ASEPTwoPin
