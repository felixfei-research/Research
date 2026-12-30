import ASEP1DActualRankStrongKV
import ASEPFiniteRangeMarkedUniformPathCompletion
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3500000
theorem lineLiftedCylinderGraph_inner (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (L R U:ℤ) (hL:0≤L) (hR:0≤R) (hU:0≤U) (hZ:∀z∈S,|z|≤L)
    (F G:LineCylinderSpace) (hF:orderPhysicalSupport R F.1) (hG:orderPhysicalSupport U G.1):
    inner ℝ (lineCylinderToLp ρ hρ hρ1 F) (lineCylinderToLp ρ hρ hρ1 (lineGeneratorLinear true S hS p hp L hL hZ G))=
      (inner ℂ (actualPalmCylinderLp (lineCylinderWindow R) (lineCylinderCoeff ρ R F.1) (lineCylinderCoeff_support ρ R F.1))
      (asepFiniteRangeCylinderGeneratorLp ρ (embeddedSupport S) (embeddedRate p) (lineCylinderWindow U) (lineCylinderCoeff ρ U G.1) (lineCylinderCoeff_support ρ U G.1))).re:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let V:=lineCylinderWindow R
  let W:=lineCylinderWindow U
  let f:=lineCylinderCoeff ρ R F.1
  let g:=lineCylinderCoeff ρ U G.1
  let W':=asepFiniteRangeCylinderSupport D W
  let g':=asepFiniteRangeCylinderGenerator ρ D q W g
  have hf:∀B,¬B⊆V→f B=0:=lineCylinderCoeff_support ρ R F.1
  have hg:∀B,¬B⊆W→g B=0:=lineCylinderCoeff_support ρ U G.1
  have hg':∀B,¬B⊆W'→g' B=0:=asepFiniteRangeCylinderGeneratorSupport ρ D q W g hg
  let A:=lineGeneratorLinear true S hS p hp L hL hZ G
  have hA:∀η:Site→Bool,actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) W' g' η=(A.1 (lineConfig η):ℂ):=by
    intro η
    unfold W' g' D q W g
    rw [lineCylinder_generator_eval ρ hρ hρ1 S p hS U L hU hL hZ G.1 hG]
    change (lineGeneratorRaw true S p U L G.1 (lineConfig η):ℂ)=_
    rw [←lineGeneratorLinear_evalRadius true S hS p hp L U hL hU hZ G hG]
  exact cylinderPairLift_inner ρ hρ hρ1 F A V W' f g' hf hg' (fun η=>lineCylinderCoeff_eval ρ hρ hρ1 R F.1 hF η) hA
theorem lineLiftedCylinderGraph_energyDistance (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z) (hpos:0<∑z∈S,p z) (L R U:ℤ) (hL:0≤L) (hR:0≤R) (hU:0≤U) (hZ:∀z∈S,|z|≤L)
    (F G:LineCylinderSpace) (hF:orderPhysicalSupport R F.1) (hG:orderPhysicalSupport U G.1):
    2*actualPalmGraphEnergy
      ((actualPalmCylinderLp (lineCylinderWindow R) (lineCylinderCoeff ρ R F.1) (lineCylinderCoeff_support ρ R F.1),
        asepFiniteRangeCylinderGeneratorLp ρ (embeddedSupport S) (embeddedRate p) (lineCylinderWindow R) (lineCylinderCoeff ρ R F.1) (lineCylinderCoeff_support ρ R F.1))-
       (actualPalmCylinderLp (lineCylinderWindow U) (lineCylinderCoeff ρ U G.1) (lineCylinderCoeff_support ρ U G.1),
        asepFiniteRangeCylinderGeneratorLp ρ (embeddedSupport S) (embeddedRate p) (lineCylinderWindow U) (lineCylinderCoeff ρ U G.1) (lineCylinderCoeff_support ρ U G.1)))=
        ‖lineJumpVector true ρ hρ hρ1 S hS p L hZ F-lineJumpVector true ρ hρ hρ1 S hS p L hZ G‖^2:=by
  rw [←lineJumpVector_sub,lineJumpVector_normSq true ρ hρ hρ1 S hS p hp hpos L hL hZ (F-G)]
  unfold actualPalmGraphEnergy
  simp only [Prod.fst_sub,Prod.snd_sub,inner_sub_left,inner_sub_right,Complex.sub_re,map_sub]
  rw [←lineLiftedCylinderGraph_inner ρ hρ hρ1 S hS p hp L R R hL hR hR hZ F F hF hF,
      ←lineLiftedCylinderGraph_inner ρ hρ hρ1 S hS p hp L R U hL hR hU hZ F G hF hG,
      ←lineLiftedCylinderGraph_inner ρ hρ hρ1 S hS p hp L U R hL hU hR hZ G F hG hF,
      ←lineLiftedCylinderGraph_inner ρ hρ hρ1 S hS p hp L U U hL hU hU hZ G G hG hG]
  ring
#print axioms lineLiftedCylinderGraph_inner
#print axioms lineLiftedCylinderGraph_energyDistance
end
end ASEP1D
