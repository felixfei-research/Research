import ASEPFiniteRangeReferenceCorrectorGraphEquality
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 1000000

theorem asepFiniteRangeReferenceCorrectorResidualEquation (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p t:Site→ℝ) (hp:∀i,0≤p i) (ht:∀i,0≤t i) (hpos:0<∑i∈D,p i) (htpos:0<∑i∈D,t i)
    (q:Fin 4→ℝ) (hq:∀i,0≤q i) (hqpos:0<∑i:Fin 4,q i)
    (hEq:(actualPalmCylinderGraph ρ q).topologicalClosure≤(asepFiniteRangeCylinderGraph ρ D t).topologicalClosure)
    (k:Fin 2) (n:ℕ):
    let a:=asepFiniteRangeReferenceCorrectorActualPair D hD ρ hρ hρ1 t ht htpos q k n
    let c:=asepFiniteRangeReferenceCorrectorActualPair D hD ρ hρ hρ1 p hp hpos q k n
    asepFiniteRangeDriftCloud ρ D p k+(c.1.2)-(actualPalmCorrectorGridMass n:ℂ) • c.1.1=
      actualPalmTaggedCorrectorResidual ρ hρ hρ1 q hq hqpos (actualPalmCorrectorGridMass n) k+
      (c.1.2-a.1.2)+(asepFiniteRangeDriftCloud ρ D p k-actualPalmTaggedDriftCloud ρ q k):=by
  intro a c
  have he:=asepFiniteRangeReferenceCorrectorGraphEquality D hD ρ hρ hρ1 t ht htpos q hq hqpos hEq k n
  have hsecond:a.1.2=actualPalmTaggedCorrectorGenerator ρ hρ hρ1 q hq hqpos (actualPalmCorrectorGridMass n) k:=congrArg Prod.snd he
  have hfirst:c.1.1=actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ q k:=
    asepFiniteRangeReferenceCorrectorActualFirst D hD ρ hρ hρ1 p hp hpos q k n
  rw [hsecond,hfirst]
  have H:=actualPalmTaggedResidualEquation ρ hρ hρ1 q hq hqpos (actualPalmCorrectorGridMass n) (actualPalmCorrectorGridMassPositive n) k
  rw [add_comm] at H
  rw [eq_sub_of_add_eq H]
  abel

#print axioms asepFiniteRangeReferenceCorrectorResidualEquation
end
end ASEPTwoPin
