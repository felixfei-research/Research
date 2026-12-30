import ASEP1DMarkedGeneratorExact
import ASEPFiniteRangeMarkedEnvironmentNaturalDynkin
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 8000000
theorem actualMarkedCylinder_Dynkin (S:Finset ℤ) (hS:0∉S) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (R L:ℤ) (hR:0≤R) (hL:0≤L) (hZ:∀z∈S,|z|≤L)
    (F:(ℤ→Bool)→ℝ) (hF:orderPhysicalSupport R F) (s d:NNReal)
    (B:Set (ASEPFiniteRangeMarkedRealTimePath (embeddedSupport S)))
    (hB:@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast (embeddedSupport S) s) B):
    ∫a in B,(F (envAt S a (s+d))-F (envAt S a s)-
      ∫v in 0..(d:ℝ),markedEnvGenerator S p R L F (envAt S a (s+v.toNNReal))) ∂pathLaw S ρ hρ hρ1 p hp=0:=by
  let D:=embeddedSupport S
  let V:=lineCylinderWindow R
  let g:=lineCylinderCoeff ρ R F
  have hP:0<∑z∈D,embeddedRate p z:=by unfold D;rw [embeddedSupport_total];exact hpos
  have H:=asepFiniteRangeMarkedNaturalPastEnvDynkin D ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp) hP V g (lineCylinderCoeff_support ρ R F) s d B hB
  have hE:∀a:ASEPFiniteRangeMarkedRealTimePath D,asepFiniteRangeMarkedEnvDynkinIncrement D ρ (embeddedRate p) V g s d a=
      F (envAt S a (s+d))-F (envAt S a s)-
      ∫v in 0..(d:ℝ),markedEnvGenerator S p R L F (envAt S a (s+v.toNNReal)):=by
    intro a
    unfold asepFiniteRangeMarkedEnvDynkinIncrement asepFiniteRangeMarkedSupIntegrated
    simp_rw [asepFiniteRangeMarkedEnvCylinderEval]
    unfold D V g
    rw [lineCylinderCoeff_eval ρ hρ hρ1 R F hF,lineCylinderCoeff_eval ρ hρ hρ1 R F hF]
    simp_rw [lineCylinder_generator_eval ρ hρ hρ1 S p hS R L hR hL hZ F hF,Complex.ofReal_re]
    rfl
  simp_rw [hE] at H
  exact H
#print axioms actualMarkedCylinder_Dynkin
end
end ASEP1D
