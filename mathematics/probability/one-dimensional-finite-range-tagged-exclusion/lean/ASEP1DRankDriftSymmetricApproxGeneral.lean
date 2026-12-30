import ASEP1DRankDriftSymmetricApprox
import ASEP1DActualRankWeakEndpointNegligibleGeneral
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 10000000
theorem rankDrift_symmetricApprox_general (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (δ:ℝ) (hδ:0<δ) (hControl:RankControlAll S p δ)
    (ε:ℝ) (hε:0<ε):
    ∃F:LineCylinderSpace,∀G:LineCylinderSpace,
      |inner ℝ (lineCylinderToLp ρ hρ hρ1 (rankDriftCylinderVector S hS p hp L hL hZ+lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ F)) (lineCylinderToLp ρ hρ hρ1 G)|
        ≤ε*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ G‖:=by
  let A:=lineJumpLinear true ρ hρ hρ1 S hS p L hZ
  let T:=lineCylinderToLp ρ hρ hρ1
  let b:=T (rankDriftCylinderVector S hS p hp L hL hZ)
  let B:LineCylinderSpace→ₗ[ℝ]ℝ:=(2:ℝ)•((innerSL ℝ b).toLinearMap.comp T)
  let C:=Real.sqrt (rankDualEnergyConstant_general S p δ L/δ)
  have hC:0≤C:=Real.sqrt_nonneg _
  have hB(G:LineCylinderSpace):|B G|≤(2*C)*‖A G‖:=by
    let a:LineL2 ρ hρ hρ1×LineL2 ρ hρ hρ1:=(T G,T (lineGeneratorLinear true S hS p hp L hL hZ G))
    have ha:a∈(lineGeneratorGraph true S hS p hp L hL hZ ρ hρ hρ1).topologicalClosure:=
      Submodule.le_topologicalClosure _ ⟨G,rfl⟩
    have H:=rankDrift_closedGraphDualBound_general S hS ρ hρ hρ1 p hp hpos L hL hZ δ hδ hControl a ha
    change δ*(inner ℝ b (T G))^2≤rankDualEnergyConstant_general S p δ L*(-2*inner ℝ (T G) (T (lineGeneratorLinear true S hS p hp L hL hZ G))) at H
    rw [←lineJumpVector_normSq true ρ hρ hρ1 S hS p hp hpos L hL hZ G] at H
    have HH:|inner ℝ b (T G)|≤C*‖A G‖:=by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs,mul_pow,Real.sq_sqrt (div_nonneg (rankDualEnergyConstant_nonneg_general S p δ _) hδ.le),div_mul_eq_mul_div]
      apply (le_div_iff₀ hδ).2
      simpa [A,mul_comm] using H
    change |2*inner ℝ b (T G)|≤_
    rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    linarith [mul_le_mul_of_nonneg_left HH (by norm_num:0≤(2:ℝ))]
  obtain ⟨F,hF⟩:=hilbertDualRange_approx A B (2*C) (by positivity) hB (2*ε) (by positivity)
  refine ⟨F,?_⟩
  intro G
  have H:=hF G
  change |2*inner ℝ b (T G)-inner ℝ (A F) (A G)|≤2*ε*‖A G‖ at H
  rw [real_inner_comm (A G) (A F)] at H
  change |2*inner ℝ b (T G)-inner ℝ (lineJumpVector true ρ hρ hρ1 S hS p L hZ G) (lineJumpVector true ρ hρ hρ1 S hS p L hZ F)|≤_ at H
  rw [lineMarkedJump_pairSymmetric ρ hρ hρ1 S hS hsym p hp hpos L hL hZ G F,real_inner_comm (T (lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ F)) (T G)] at H
  rw [map_add,inner_add_left]
  have E:2*(inner ℝ b (T G)+inner ℝ (T (lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ F)) (T G))=
      2*inner ℝ b (T G) - -2*inner ℝ (T (lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ F)) (T G):=by ring
  rw [←E,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))] at H
  change |inner ℝ b (T G)+inner ℝ (T (lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ F)) (T G)|≤ε*‖A G‖
  linarith
#print axioms rankDrift_symmetricApprox_general
end
end ASEP1D
