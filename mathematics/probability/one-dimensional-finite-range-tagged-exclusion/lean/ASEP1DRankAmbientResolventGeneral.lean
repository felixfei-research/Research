import ASEP1DRankAmbientResolvent
import ASEP1DRankFluxClosedGraphGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem actualRankAmbientResolvent_exists_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (p:ℤ→ℝ) (hp:∀z,0≤p z) (δ:ℝ) (hδ:0<δ)
    (hControl:RankControlAll S p δ)
    (hS0:0∉S) (L:ℤ) (hL:1≤L) (hZ:∀z∈S,|z|≤L) (hpos:0<∑z∈S,p z)
    (lam:ℝ) (hlam:0<lam):
    ∃u J:LineL2 ρ hρ hρ1,
      (u,lam•u-lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ))∈
        (lineGeneratorGraph true S hS0 p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure∧
      (u,lam•u-(J-orderRerootHilbert ρ hρ hρ1 (-1) J))∈
        (lineGeneratorGraph false S hS0 p hp L (by omega) hZ ρ hρ hρ1).topologicalClosure∧
      lam*‖u‖^2-inner ℝ u (lam•u-lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ))≤2*rankDualEnergyConstant_general S p δ L/δ∧
      δ*‖J-actualRankFluxToLp ρ hρ hρ1 S p 0‖^2≤8*rankFluxConstantB_general S p δ L*rankDualEnergyConstant_general S p δ L/δ:=by
  obtain ⟨a,ha,he⟩:=actualRankDrift_resolventExists S hS0 ρ hρ hρ1 p hp hpos L hL hZ lam hlam
  let b:=lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS0 p hp L (by omega) hZ)
  have hv:a.2=lam•a.1-b:=by change lam•a.1-a.2=b at he;rw [←he];abel
  obtain ⟨J,hJ,hU⟩:=rankFlux_closedGraphDivergence_general ρ hρ hρ1 S p hp δ hδ hControl hS0 L (by omega) hZ hpos a ha
  have hE:=rankDrift_resolvent_uniformEnergy_general S hS0 ρ hρ hρ1 p hp hpos L (by omega) hZ δ hδ hControl lam hlam a ha he
  refine ⟨a.1,J,?_,?_,?_,?_⟩
  · rw [←hv];exact ha
  · change (a.1,b+a.2-(J-orderRerootHilbert ρ hρ hρ1 (-1) J))∈_ at hU
    rw [hv,show b+(lam•a.1-b)=lam•a.1 by abel] at hU
    exact hU
  · rw [←hv];exact hE
  · have hB:=rankFluxConstantB_nonneg_general S p δ L
    have hN:0≤lam*‖a.1‖^2:=mul_nonneg hlam.le (sq_nonneg _)
    have hW:-2*inner ℝ a.1 a.2≤4*rankDualEnergyConstant_general S p δ L/δ:=by rw [show 4*rankDualEnergyConstant_general S p δ L/δ=2*(2*rankDualEnergyConstant_general S p δ L/δ) by ring];linarith only [hE,hN]
    calc
      _≤2*rankFluxConstantB_general S p δ L*(-2*inner ℝ a.1 a.2):=hJ
      _≤2*rankFluxConstantB_general S p δ L*(4*rankDualEnergyConstant_general S p δ L/δ):=mul_le_mul_of_nonneg_left hW (mul_nonneg (by norm_num) hB)
      _=_:=by ring
#print axioms actualRankAmbientResolvent_exists_general
end
end ASEP1D
