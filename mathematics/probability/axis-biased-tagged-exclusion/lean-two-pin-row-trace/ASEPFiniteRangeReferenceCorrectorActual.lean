import ASEPFiniteRangeReferenceResidualCoreDual
import ASEPFiniteRangeSectorActualDifferenceStrong
import ASEPActualPalmCorrectorArrowGradientLimit
import ASEPActualPalmTaggedCorrectorGridGraph
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeReferenceCorrectorActualPair (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (q:Fin 4→ℝ) (k:Fin 2) (n:ℕ):
    (asepFiniteRangeCylinderGraph ρ D p).topologicalClosure:=
  let f:=actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ q k
  let hf:actualDegreeAtMost 1 f:=fun B hB=>actualPalmTaggedCorrectorFirstChaos _ ρ q k B (by omega)
  let v:=asepFiniteRangeFiniteDegreeGeneratorChoice ρ hρ hρ1 D hD p hp hpos 1 f hf
  ⟨(f,v),asepFiniteRangeDegreeGraphClosedSubset ρ D p 1
    (asepFiniteRangeFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 D hD p hp hpos 1 f hf)⟩

theorem asepFiniteRangeReferenceCorrectorActualDegree (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (p:Site→ℝ) (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (q:Fin 4→ℝ) (k:Fin 2) (n:ℕ):
    actualDegreeAtMost 2 (asepFiniteRangeReferenceCorrectorActualPair D hD ρ hρ hρ1 p hp hpos q k n).1.2:=by
  let f:=actualPalmTaggedCorrectorCloudAllMass (actualPalmCorrectorGridMass n) ρ q k
  have hf:actualDegreeAtMost 1 f:=fun B hB=>actualPalmTaggedCorrectorFirstChaos _ ρ q k B (by omega)
  let v:=asepFiniteRangeFiniteDegreeGeneratorChoice ρ hρ hρ1 D hD p hp hpos 1 f hf
  change actualDegreeAtMost 2 v
  have hv:(f,v)∈(asepFiniteRangeDegreeGraph ρ D p 1).topologicalClosure:=
    asepFiniteRangeFiniteDegreeGeneratorChoiceGraph ρ hρ hρ1 D hD p hp hpos 1 f hf
  exact asepFiniteRangeDegreeGraphOutputDegree ρ hρ hρ1 D hD p hp hpos 1 (f,v) hv

#print axioms asepFiniteRangeReferenceCorrectorActualDegree
end
end ASEPTwoPin
