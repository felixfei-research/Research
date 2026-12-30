import ASEP1DRankCorrectedCharacteristicSquare
import ASEP1DRankCorrectedGaussianCharacteristicGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankCorrectedCylinder_gaussianCharacteristicSquare_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:1≤L) (hZ:∀z∈S,|z|≤L)
    (hPerm:RankPermutationControl ρ hρ hρ1 S hS p L hZ)
    (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    let μ:=pathLaw S ρ hρ hρ1 p hp
    let M:=actualRankCorrectedCylinderMartingale S ρ p hp R F
    let c:=‖rankRawArrowVector ρ hρ hρ1 S p L hZ+lineJumpVector true ρ hρ hρ1 S hS p L hZ F‖^2
    Tendsto (fun n:ℕ=>∫a,asepCharacteristicPhase ((n:ℝ)⁻¹*(M ((n^2:ℕ):NNReal) a-M 0 a)) ∂μ)
      atTop (𝓝 (Real.exp (-(c/2)):ℂ)):=by
  dsimp only
  obtain ⟨b,hb,H⟩:=rankCorrectedCylinder_gaussianCharacteristic_general ρ hρ hρ1 S hS hsym p hp hpos R L hR hL hZ hPerm F hF
  have he:=rankCorrectedArrowVector_normSq ρ hρ hρ1 S hS p hp L R (by omega) hR hZ F hF
  rw [he]
  exact asepNatShiftedLimit _ _ b H
#print axioms rankCorrectedCylinder_gaussianCharacteristicSquare_general
end
end ASEP1D
