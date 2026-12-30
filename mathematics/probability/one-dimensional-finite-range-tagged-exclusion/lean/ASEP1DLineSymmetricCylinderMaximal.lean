import ASEP1DMarkedCompletedEnvPath
import ASEPFiniteRangeSymmetricCylinderMaximal
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2800000
theorem lineSymCylinder_maximal (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace)
    (T:NNReal) (ε:ℝ) (hε:0<ε):
    (pathLaw S ρ hρ hρ1 p hp) {a|∃t:NNReal,t≤T∧ε < |lineCylinderIntegral true S (lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ F) t a|}
      ≤ENNReal.ofReal (8*(T:ℝ)*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ F‖^2/ε^2):=by
  obtain ⟨R,hR,hF⟩:=F.2.2.2
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let V:=lineCylinderWindow R
  let g:=lineCylinderCoeff ρ R F.1
  have hq:=embeddedRate_nonneg p hp
  have hqp:0<∑z∈D,q z:=by unfold D q;rw [embeddedSupport_total];exact hpos
  have hD:=embeddedSupport_nonzero S hS
  have hG:=lineCylinderCoeff_support ρ R F.1
  have hreal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0:=by intro η;rw [lineCylinderCoeff_eval ρ hρ hρ1 R F.1 hF];rfl
  have H:=asepFiniteRangeSymmetricCylinderAdditiveMaximal D hD (embeddedSupport_negClosed S hsym) ρ hρ hρ1 q hq hqp V g hG hreal T ε hε
  have E:‖lineJumpVector true ρ hρ hρ1 S hS p L hZ F‖^2=
      2*actualPalmGraphEnergy (actualPalmCylinderLp V g hG,asepFiniteRangeCylinderGeneratorLp ρ D q V g hG):=by
    rw [lineJumpVector_normSq true ρ hρ hρ1 S hS p hp hpos L hL hZ F,lineLiftedCylinderGraph_inner ρ hρ hρ1 S hS p hp L R R hL hR hR hZ F F hF hF]
    unfold actualPalmGraphEnergy
    dsimp only;ring
  change _≤ENNReal.ofReal (16*(T:ℝ)*actualPalmGraphEnergy (actualPalmCylinderLp V g hG,asepFiniteRangeCylinderGeneratorLp ρ D q V g hG)/ε^2) at H
  rw [show 16*(T:ℝ)*actualPalmGraphEnergy (actualPalmCylinderLp V g hG,asepFiniteRangeCylinderGeneratorLp ρ D q V g hG)=8*(T:ℝ)*‖lineJumpVector true ρ hρ hρ1 S hS p L hZ F‖^2 by rw [E];ring] at H
  simpa only [D,q,V,g,lineSymCylinderAdditive_eq ρ hρ hρ1 S hS p hp L R hL hR hZ F hF,abs_neg] using H
#print axioms lineSymCylinder_maximal
end
end ASEP1D
