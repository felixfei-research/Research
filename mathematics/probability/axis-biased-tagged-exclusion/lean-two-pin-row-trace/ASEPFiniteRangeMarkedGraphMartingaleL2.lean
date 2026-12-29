import ASEPFiniteRangeMarkedGraphMartingaleDistance
import ASEPActualPalmMarkedGraphMartingaleL2
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section

def asepFiniteRangeMarkedCylinderMartingaleL2Vector (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (T:NNReal):
    Lp ℝ 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=
  (asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g T).toLp _

theorem asepFiniteRangeMarkedCylinderMartingaleL2Distance (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0)
    (hRg:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (hRh:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W h η).im=0) (T:NNReal):
    let q:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp V g hg,asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)
    let r:GlobalCloudL2×GlobalCloudL2:=(actualPalmCylinderLp W h hh,asepFiniteRangeCylinderGeneratorLp ρ D p W h hh)
    ‖asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos V g T-
      asepFiniteRangeMarkedCylinderMartingaleL2Vector D ρ hρ hρ1 p hp hpos W h T‖^2=
      2*(T:ℝ)*actualPalmGraphEnergy (q-r):=by
  dsimp only
  unfold asepFiniteRangeMarkedCylinderMartingaleL2Vector
  rw [←MemLp.toLp_sub,actualPalmRealLpSquareIntegral]
  exact asepFiniteRangeMarkedCylinderMartingaleDistance D hD ρ hρ hρ1 p hp hpos V W g h hg hh hRg hRh T

#print axioms asepFiniteRangeMarkedCylinderMartingaleL2Distance
end
end ASEPTwoPin
