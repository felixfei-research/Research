import ASEP1DMarkedGeneratorAdjoint
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2500000
theorem lineSymGenerator_average (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace):
    lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ F=
      (1/2:ℝ)•(lineGeneratorLinear true S hS p hp L hL hZ F+lineGeneratorLinear true S hS (fun z=>p (-z)) (fun z=>hp _) L hL hZ F):=by
  obtain ⟨R,hR,hF⟩:=F.2.2.2
  apply Subtype.ext
  funext η
  change (lineGeneratorLinear true S hS (lineSymRate p) _ L hL hZ F).1 η=(1/2:ℝ)*((lineGeneratorLinear true S hS p hp L hL hZ F).1 η+(lineGeneratorLinear true S hS (fun z=>p (-z)) _ L hL hZ F).1 η)
  rw [lineGeneratorLinear_evalRadius true S hS _ _ L R hL hR hZ F hF,lineGeneratorLinear_evalRadius true S hS p hp L R hL hR hZ F hF,lineGeneratorLinear_evalRadius true S hS (fun z=>p (-z)) _ L R hL hR hZ F hF]
  simp only [lineGeneratorRaw,if_true,markedEnvGenerator,lineSymRate]
  rw [←Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  ring
theorem lineMarkedJump_pairSymmetric (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F G:LineCylinderSpace):
    inner ℝ (lineJumpVector true ρ hρ hρ1 S hS p L hZ F) (lineJumpVector true ρ hρ hρ1 S hS p L hZ G)=
      -2*inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ G)):=by
  let A:=lineJumpLinear true ρ hρ hρ1 S hS p L hZ
  let B:=lineCylinderToLp ρ hρ hρ1
  let P:=lineGeneratorLinear true S hS p hp L hL hZ
  let Q:=lineGeneratorLinear true S hS (fun z=>p (-z)) (fun z=>hp _) L hL hZ
  have H(X:LineCylinderSpace):‖A X‖^2= -2*inner ℝ (B X) (B (P X)):=lineJumpVector_normSq true ρ hρ hρ1 S hS p hp hpos L hL hZ X
  have E:=H (F+G)
  rw [map_add,map_add,map_add,map_add] at E
  simp only [←real_inner_self_eq_norm_sq,inner_add_left,inner_add_right] at E
  have HF:=H F
  have HG:=H G
  rw [←real_inner_self_eq_norm_sq] at HF HG
  have hAdj:inner ℝ (B G) (B (P F))=inner ℝ (B F) (B (Q G)):=by
    have H:=lineMarkedGenerator_reflectedAdjoint ρ hρ hρ1 S hS hsym p hp L hL hZ G F
    exact H.trans (real_inner_comm _ _)
  change inner ℝ (A F) (A G)= -2*inner ℝ (B F) (B (lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ G))
  rw [lineSymGenerator_average S hS p hp L hL hZ G,map_smul,map_add,inner_smul_right,inner_add_right]
  change _= -2*((1/2:ℝ)*(inner ℝ (B F) (B (P G))+inner ℝ (B F) (B (Q G))))
  rw [real_inner_comm (A G) (A F),hAdj] at E
  rw [←real_inner_comm (A F) (A G)]
  linarith only [E,HF,HG]
#print axioms lineSymGenerator_average
#print axioms lineMarkedJump_pairSymmetric
end
end ASEP1D
