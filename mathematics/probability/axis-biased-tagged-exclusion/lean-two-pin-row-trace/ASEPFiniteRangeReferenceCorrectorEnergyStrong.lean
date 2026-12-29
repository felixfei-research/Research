import ASEPFiniteRangeReferenceCorrectorGraphEquality
import ASEPFiniteRangeGenericReferenceEnergyStrong
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1500000
theorem asepFiniteRangeReferenceCorrectorEnergyStrong (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (D:Finset Site) (hD:∀z∈D,z≠0) (p t:Site→ℝ)
    (hp:∀i,0≤p i) (ht:∀i,0≤t i) (hpos:0<∑i∈D,p i) (htpos:0<∑i∈D,t i)
    (q:Fin 4→ℝ) (hq:∀i,0≤q i) (hqpos:0<∑i:Fin 4,q i)
    (hEq:(actualPalmCylinderGraph ρ q).topologicalClosure≤(asepFiniteRangeCylinderGraph ρ D t).topologicalClosure)
    (S:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos→L[ℂ]
       asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD p hp hpos)
    (hS:∀f,S (asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD t ht htpos f)=
      asepFiniteRangeCommonCylinderEnergyLift ρ hρ hρ1 D hD p hp hpos f)
    (k:Fin 2) (hv:∃i,actualPalmTaggedVelocity q i≠0):
    let a:=fun n=>asepFiniteRangeReferenceCorrectorActualPair D hD ρ hρ hρ1 t ht htpos q k n
    let c:=fun n=>asepFiniteRangeReferenceCorrectorActualPair D hD ρ hρ hρ1 p hp hpos q k n
    ∃u:asepFiniteRangeTrueEnergyHilbertSubmodule ρ hρ hρ1 D hD t ht htpos,
      Tendsto (fun n=>asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD t ht htpos (a n)) atTop (𝓝 u)∧
      Tendsto (fun n=>asepFiniteRangeGraphEnergyLinear ρ hρ hρ1 D hD p hp hpos (c n)) atTop (𝓝 (S u)):=by
  intro a c
  let b(n:ℕ):(actualPalmCylinderGraph ρ q).topologicalClosure:=⟨actualPalmTaggedCorrectorGridPair ρ hρ hρ1 q hq hqpos k n,
    actualPalmTaggedCorrectorGridPairClosed ρ hρ hρ1 q hq hqpos k n⟩
  have he:∀n,(b n).1=(a n).1:=fun n=>(asepFiniteRangeReferenceCorrectorGraphEquality D hD ρ hρ hρ1 t ht htpos q hq hqpos hEq k n).symm
  have hc:∀n,(a n).1.1=(c n).1.1:=fun n=>(asepFiniteRangeReferenceCorrectorActualFirst D hD ρ hρ hρ1 t ht htpos q k n).trans (asepFiniteRangeReferenceCorrectorActualFirst D hD ρ hρ hρ1 p hp hpos q k n).symm
  have hC:CauchySeq (fun n=>actualPalmArrowGradientLinear ρ hρ hρ1 q hq hqpos (b n)):=by
    apply Tendsto.cauchySeq (x:=actualPalmCorrectorArrowGradientLimit ρ hρ hρ1 q hq hqpos k hv)
    change Tendsto (fun n=>actualPalmCorrectorArrowGradient ρ hρ hρ1 q hq hqpos (actualPalmCorrectorGridMass n) k) atTop _
    exact (actualPalmCorrectorArrowGradientStrongLimit ρ hρ hρ1 q hq hqpos k hv).comp actualPalmCorrectorGridMassLimit
  exact asepFiniteRangeGenericReferenceEnergyStrong ρ hρ hρ1 D hD p t hp ht hpos htpos q hq hqpos S hS a b c he hc hC

#print axioms asepFiniteRangeReferenceCorrectorEnergyStrong
end
end ASEPTwoPin
