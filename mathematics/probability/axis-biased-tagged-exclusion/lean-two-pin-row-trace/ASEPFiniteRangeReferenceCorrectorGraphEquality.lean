import ASEPFiniteRangeReferenceCorrectorActual
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangeReferenceCorrectorActualFirst (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (q:Fin 4→ℝ) (k:Fin 2) (n:ℕ):
    (asepFiniteRangeReferenceCorrectorActualPair D hD ρ hρ hρ1 p hp hpos q k n).1.1=
      actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ q k:=rfl

theorem asepFiniteRangeReferenceCorrectorGraphEquality (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (q:Fin 4→ℝ) (hq:∀i,0≤q i) (hqpos:0<∑i:Fin 4,q i)
    (hEq:(actualPalmCylinderGraph ρ q).topologicalClosure≤(asepFiniteRangeCylinderGraph ρ D p).topologicalClosure)
    (k:Fin 2) (n:ℕ):
    (asepFiniteRangeReferenceCorrectorActualPair D hD ρ hρ hρ1 p hp hpos q k n).1=
      actualPalmTaggedCorrectorGridPair ρ hρ hρ1 q hq hqpos k n:=by
  let a:=asepFiniteRangeReferenceCorrectorActualPair D hD ρ hρ hρ1 p hp hpos q k n
  let b:=actualPalmTaggedCorrectorGridPair ρ hρ hρ1 q hq hqpos k n
  have he:a.1.1=b.1:=asepFiniteRangeReferenceCorrectorActualFirst D hD ρ hρ hρ1 p hp hpos q k n
  have hb:b∈asepFiniteRangeClosedGeneratorGraph ρ D p:=hEq (actualPalmTaggedCorrectorGridPairClosed ρ hρ hρ1 q hq hqpos k n)
  exact Prod.ext he (asepFiniteRangeClosedGraphSecondUnique ρ hρ hρ1 D hD p hp hpos a.1 b a.2 hb he)

#print axioms asepFiniteRangeReferenceCorrectorActualFirst
#print axioms asepFiniteRangeReferenceCorrectorGraphEquality
end
end ASEPTwoPin
