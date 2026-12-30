import ASEP1DAmbientMarkedHilbertForm
import ASEP1DAnchorWeightedClosedGradientGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem lineMarkedAmbient_cylinderHilbertEnergy_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (F:LineCylinderSpace):
    δ*(-2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear false S hS0 p hp L hL hZ F)))≤
      (2*δ+2*restoreEnergyConstant_general S p δ L)*(-2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS0 p hp L hL hZ F))) :=by
  let R:=physicalCylinderRadius F
  have hR:=physicalCylinderRadius_spec F
  rw [lineAmbientGeneratorEnergy_eq S hS0 ρ hρ hρ1 p hp hpos L R hL hR.1 hZ F hR.2,lineMarkedGeneratorEnergy_eq S hS0 ρ hρ hρ1 p hp hpos L R hL hR.1 hZ F hR.2]
  obtain ⟨hM,⟨C,hC⟩,_⟩:=F.2
  exact ambientMarked_cylinderFormComparison_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L R hL hR.1 hZ F.1 hM C hC hR.2
#print axioms lineMarkedAmbient_cylinderHilbertEnergy_general
end
end ASEP1D
