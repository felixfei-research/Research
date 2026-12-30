import ASEP1DSymmetricCylinderFourthTerminal
import ASEP1DGenericWeakClosure
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem lineMarkedDynkin_terminalFourth (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace):
    ∃C:ℝ,0≤C∧∀T:NNReal,
      Integrable (fun a=>(lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ F T a)^4) (pathLaw S ρ hρ hρ1 p hp)∧
      (∫a,(lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ F T a)^4∂pathLaw S ρ hρ hρ1 p hp)≤C*((T:ℝ)^2+(T:ℝ)):=by
  obtain ⟨R,hR,hF⟩:=F.2.2.2
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let V:=lineCylinderWindow R
  let g:=lineCylinderCoeff ρ R F.1
  have hreal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0:=by intro η;rw [lineCylinderCoeff_eval ρ hρ hρ1 R F.1 hF];rfl
  have hq:=embeddedRate_nonneg p hp
  have hqp:0<∑z∈D,q z:=by unfold D q;rw [embeddedSupport_total];exact hpos
  have hD:=embeddedSupport_nonzero S hS
  have hG:=lineCylinderCoeff_support ρ R F.1
  let K:=asepFiniteRangeMarkedCylinderIncrementBoundConst D ρ q V g
  let J:=‖asepFiniteRangeMarkedCylinderBracketObs D ρ q V g‖
  let C:=4*J^2+3*K^2*J
  refine ⟨C,by unfold C;positivity,?_⟩
  intro T
  let μ:=pathLaw S ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedEnvMartingale D ρ q V g T
  let Y:=lineDynkinL2 true S hS ρ hρ hρ1 p hp L hL hZ F T
  have h0:∀a,asepFiniteRangeMarkedEnvMartingale D ρ q V g 0 a=0:=by
    intro a;unfold asepFiniteRangeMarkedEnvMartingale asepFiniteRangeMarkedAdaptedSupIntegral;simp
  have he:Y=ᵐ[μ] M:=by
    have h:=asepFiniteRangeMarkedEnvMartingaleIncrementAE D ρ hρ hρ1 q hq hqp V g
    filter_upwards [h,MemLp.coeFn_toLp (lineDynkinIncrement_memLp true S hS ρ hρ hρ1 p hp L hL hZ F 0 T)] with a ha hb
    have H:=ha 0 T
    rw [zero_add,h0,sub_zero] at H
    change Y a=M a
    change Y a=lineDynkinIncrement true S hS p hp L hL hZ F 0 T a at hb
    change M a=_ at H
    rw [hb,H]
    unfold asepFiniteRangeMarkedEnvDynkinIncrement asepFiniteRangeMarkedSupIntegrated lineDynkinIncrement
    simp_rw [asepFiniteRangeMarkedEnvCylinderEval]
    unfold D V g
    rw [lineCylinderCoeff_eval ρ hρ hρ1 R F.1 hF,lineCylinderCoeff_eval ρ hρ hρ1 R F.1 hF]
    simp only [zero_add,NNReal.coe_zero]
    unfold q
    simp_rw [lineCylinder_generator_eval ρ hρ hρ1 S p hS R L hR hL hZ F.1 hF,Complex.ofReal_re]
    change _ = F.1 (lineObserved true S a T)-F.1 (lineObserved true S a 0)-∫v in 0..(T:ℝ),lineGeneratorRaw true S p R L F.1 (lineObserved true S a v.toNNReal)
    simp_rw [←lineGeneratorLinear_evalRadius true S hS p hp L R hL hR hZ F hF]
  have he4:(fun a=>Y a^4)=ᵐ[μ](fun a=>M a^4):=he.mono (fun a ha=>by change Y a^4=M a^4;rw [ha])
  have hi:Integrable (fun a=>M a^4) μ:=finiteRangeEnvMartingale_fourthIntegrable D ρ hρ hρ1 q hq hqp V g T
  refine ⟨hi.congr he4.symm,?_⟩
  change (∫a,Y a^4∂μ)≤_
  rw [integral_congr_ae he4]
  have HM:=finiteRangeEnvMartingale_terminalFourthBound D hD ρ hρ hρ1 q hq hqp V g hG hreal T
  change (∫a,M a^4∂μ)≤4*J^2*(T:ℝ)^2+3*K^2*J*(T:ℝ) at HM
  exact HM.trans (by unfold C;nlinarith [mul_nonneg (show 0≤4*J^2 by positivity) (NNReal.coe_nonneg T),mul_nonneg (show 0≤3*K^2*J by positivity) (sq_nonneg (T:ℝ))])
#print axioms lineMarkedDynkin_terminalFourth
end
end ASEP1D
