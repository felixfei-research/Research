import ASEP1DMarkedLiftedGraphEnergy
import ASEPFiniteRangeMarkedL2AdaptiveLimitMartingale
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 2600000
theorem lineMarkedLiftedDynkin_allAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L R:ℤ) (hL:0≤L) (hR:0≤R) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1):
    ∀ᵐa∂pathLaw S ρ hρ hρ1 p hp,∀T:NNReal,
      lineDynkinIncrement true S hS p hp L hL hZ F 0 T a=
      asepFiniteRangeMarkedEnvMartingale (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow R) (lineCylinderCoeff ρ R F.1) T a:=by
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let V:=lineCylinderWindow R
  let g:=lineCylinderCoeff ρ R F.1
  have hq:=embeddedRate_nonneg p hp
  have hqp:0<∑z∈D,q z:=by unfold D q;rw [embeddedSupport_total];exact hpos
  have h0:∀a,asepFiniteRangeMarkedEnvMartingale D ρ q V g 0 a=0:=by
    intro a;unfold asepFiniteRangeMarkedEnvMartingale asepFiniteRangeMarkedAdaptedSupIntegral;simp
  have h:=asepFiniteRangeMarkedEnvMartingaleIncrementAE D ρ hρ hρ1 q hq hqp V g
  filter_upwards [h] with a ha
  intro T
  have H:=ha 0 T
  rw [zero_add,h0,sub_zero] at H
  change _=asepFiniteRangeMarkedEnvMartingale D ρ q V g T a
  rw [H]
  unfold asepFiniteRangeMarkedEnvDynkinIncrement asepFiniteRangeMarkedSupIntegrated lineDynkinIncrement
  simp_rw [asepFiniteRangeMarkedEnvCylinderEval]
  unfold D V g
  rw [lineCylinderCoeff_eval ρ hρ hρ1 R F.1 hF,lineCylinderCoeff_eval ρ hρ hρ1 R F.1 hF]
  simp only [zero_add,NNReal.coe_zero]
  unfold q
  simp_rw [lineCylinder_generator_eval ρ hρ hρ1 S p hS R L hR hL hZ F.1 hF,Complex.ofReal_re]
  change _ = F.1 (lineObserved true S a T)-F.1 (lineObserved true S a 0)-∫v in 0..(T:ℝ),lineGeneratorRaw true S p R L F.1 (lineObserved true S a v.toNNReal)
  simp_rw [←lineGeneratorLinear_evalRadius true S hS p hp L R hL hR hZ F hF]
theorem lineMarkedLiftedDynkin_L2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L R:ℤ) (hL:0≤L) (hR:0≤R) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace) (hF:orderPhysicalSupport R F.1) (T:NNReal):
    lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ F T=
      asepFiniteRangeMarkedCylinderMartingaleL2Vector (embeddedSupport S) ρ hρ hρ1 (embeddedRate p) (embeddedRate_nonneg p hp)
      (by rw [embeddedSupport_total];exact hpos) (lineCylinderWindow R) (lineCylinderCoeff ρ R F.1) T:=by
  unfold lineDynkinL2 asepFiniteRangeMarkedCylinderMartingaleL2Vector
  apply MemLp.toLp_congr
  filter_upwards [lineMarkedLiftedDynkin_allAE ρ hρ hρ1 S hS p hp hpos L R hL hR hZ F hF] with a ha
  exact ha T
#print axioms lineMarkedLiftedDynkin_allAE
#print axioms lineMarkedLiftedDynkin_L2
end
end ASEP1D
