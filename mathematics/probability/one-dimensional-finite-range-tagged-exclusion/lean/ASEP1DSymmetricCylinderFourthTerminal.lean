import ASEP1DPhysicalBackwardFourthMoment
open Classical Finset BigOperators MeasureTheory Set ENNReal ProbabilityTheory Filter Topology
open ASEPTwoPin
namespace ASEP1D
noncomputable section
set_option maxHeartbeats 3000000
theorem finiteRangeEnvMartingale_terminalFourthBound (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (T:NNReal):
    let K:=asepFiniteRangeMarkedCylinderIncrementBoundConst D ρ p V g
    let C:=‖asepFiniteRangeMarkedCylinderBracketObs D ρ p V g‖
    (∫a,(asepFiniteRangeMarkedEnvMartingale D ρ p V g T a)^4∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)≤4*C^2*(T:ℝ)^2+3*K^2*C*(T:ℝ):=by
  have h0:∀a,asepFiniteRangeMarkedEnvMartingale D ρ p V g 0 a=0:=by
    intro a;unfold asepFiniteRangeMarkedEnvMartingale asepFiniteRangeMarkedAdaptedSupIntegral;simp
  have H:=asepFiniteRangeMarkedCylinderIncrementFourthBound D hD ρ hρ hρ1 p hp hpos V g hg hR 0 T (zero_le _)
  simpa only [h0,sub_zero,tsub_zero] using H
theorem lineSymCylinder_terminalFourth (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1)
    (S:Finset ℤ) (hS:0∉S) (hsym:∀z,-z∈S↔z∈S) (p:ℤ→ℝ) (hp:∀z,0≤p z)
    (hpos:0<∑z∈S,p z) (L:ℤ) (hL:0≤L) (hZ:∀z∈S,|z|≤L) (F:LineCylinderSpace):
    ∃C:ℝ,0≤C∧∀T:NNReal,
      (∫a,(lineCylinderIntegral true S (lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ F) T a)^4∂pathLaw S ρ hρ hρ1 p hp)≤C*((T:ℝ)^2+(T:ℝ)):=by
  obtain ⟨R,hR,hF⟩:=F.2.2.2
  let D:=embeddedSupport S
  let q:=embeddedRate p
  let V:=lineCylinderWindow R
  let g:=lineCylinderCoeff ρ R F.1
  have hreal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0:=by intro η;rw [lineCylinderCoeff_eval ρ hρ hρ1 R F.1 hF];rfl
  have hq:=embeddedRate_nonneg p hp
  have hqp:0<∑z∈D,q z:=by unfold D q;rw [embeddedSupport_total];exact hpos
  have hD:=embeddedSupport_nonzero S hS
  have hSym:=embeddedSupport_negClosed S hsym
  have hG:=lineCylinderCoeff_support ρ R F.1
  let K:=asepFiniteRangeMarkedCylinderIncrementBoundConst D ρ q V g
  let J:=‖asepFiniteRangeMarkedCylinderBracketObs D ρ q V g‖
  let K':=asepFiniteRangeMarkedCylinderIncrementBoundConst D ρ (fun z=>q (-z)) V g
  let J':=‖asepFiniteRangeMarkedCylinderBracketObs D ρ (fun z=>q (-z)) V g‖
  let C:=4*J^2+3*K^2*J+4*J'^2+3*K'^2*J'
  have hC:0≤C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro T
  let μ:=pathLaw S ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability _ ρ hρ hρ1 _ _
  let M:=asepFiniteRangeMarkedEnvMartingale D ρ q V g T
  let N:=asepFiniteRangeBackwardEnvDynkin D ρ q V g T T
  let X:=lineCylinderIntegral true S (lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ F) T
  have hMI:Integrable (fun a=>M a^4) μ:=finiteRangeEnvMartingale_fourthIntegrable D ρ hρ hρ1 q hq hqp V g T
  obtain ⟨hNI,hNE⟩:=finiteRangeBackwardDynkin_fourthLaw D hD hSym ρ hρ hρ1 q hq hqp V g T
  have hNI':Integrable (fun a=>N a^4) μ:=hNI
  have hXI:Integrable (fun a=>X a^4) μ:=by
    let G:=lineGeneratorLinear true S hS (lineSymRate p) (lineSymRate_nonneg p hp) L hL hZ F
    obtain ⟨B,hB⟩:=G.2.2.1
    have hX:MemLp X 2 μ:=lineCylinderIntegral_memLp true S ρ hρ hρ1 p hp G T
    apply Integrable.of_bound (hX.aestronglyMeasurable.pow 4) ((B*(T:ℝ))^4)
    apply Eventually.of_forall
    intro a
    have H:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=(T:ℝ)) (C:=B) (f:=fun v=>G.1 (lineObserved true S a v.toNNReal)) (fun v hv=>by rw [Real.norm_eq_abs];exact hB _)
    simp only [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg T)] at H
    change |X a ^ 4| ≤ _
    rw [abs_pow]
    rw [sub_zero,abs_of_nonneg (NNReal.coe_nonneg T)] at H
    exact pow_le_pow_left₀ (abs_nonneg _) H 4
  have hN0:∀a,asepFiniteRangeBackwardEnvDynkin D ρ q V g T 0 a=0:=by intro a;unfold asepFiniteRangeBackwardEnvDynkin;simp
  have Hpt:∀ᵐa∂μ,X a^4≤M a^4+N a^4:=by
    filter_upwards [asepFiniteRangeSymmetricCylinderBackwardIdentityAE D ρ hρ hρ1 q hq hqp V g T T le_rfl] with a ha
    change 2*asepFiniteRangeSymmetricCylinderAdditive D ρ q V g T a=M a+N a-asepFiniteRangeBackwardEnvDynkin D ρ q V g T (T-T) a at ha
    rw [tsub_self,hN0,sub_zero] at ha
    change 2*asepFiniteRangeSymmetricCylinderAdditive (embeddedSupport S) ρ (embeddedRate p) (lineCylinderWindow R) (lineCylinderCoeff ρ R F.1) T a=M a+N a at ha
    rw [lineSymCylinderAdditive_eq ρ hρ hρ1 S hS p hp L R hL hR hZ F hF] at ha
    change 2*(-X a)=M a+N a at ha
    have H1:(M a+N a)^2≤2*((M a)^2+(N a)^2):=by nlinarith [sq_nonneg (M a-N a)]
    have H2:(M a+N a)^4≤4*((M a)^2+(N a)^2)^2:=by
      have H:=pow_le_pow_left₀ (sq_nonneg (M a+N a)) H1 2
      nlinarith only [H]
    have H3:4*((M a)^2+(N a)^2)^2≤8*((M a)^4+(N a)^4):=by nlinarith [sq_nonneg ((M a)^2-(N a)^2)]
    rw [←ha] at H2
    nlinarith only [H2,H3,show 0≤(M a)^4 by positivity,show 0≤(N a)^4 by positivity,show 0≤(X a)^4 by positivity]
  have H:=integral_mono_ae hXI (hMI.add hNI') Hpt
  simp only [Pi.add_apply] at H
  rw [integral_add hMI hNI'] at H
  have hNE':(∫a,N a^4∂μ)=_:=hNE
  rw [hNE'] at H
  have HM:=finiteRangeEnvMartingale_terminalFourthBound D hD ρ hρ hρ1 q hq hqp V g hG hreal T
  have HN:=finiteRangeEnvMartingale_terminalFourthBound D hD ρ hρ hρ1 (fun z=>q (-z)) (fun z=>hq _) (asepFiniteRangeReflectRatePositiveSum D hSym q hqp) V g hG hreal T
  change _≤4*J^2*(T:ℝ)^2+3*K^2*J*(T:ℝ) at HM
  change _≤4*J'^2*(T:ℝ)^2+3*K'^2*J'*(T:ℝ) at HN
  exact H.trans ((add_le_add HM HN).trans (by unfold C;nlinarith [mul_nonneg (show 0≤4*J^2+4*J'^2 by positivity) (NNReal.coe_nonneg T),mul_nonneg (show 0≤3*K^2*J+3*K'^2*J' by positivity) (sq_nonneg (T:ℝ))]))
#print axioms finiteRangeEnvMartingale_terminalFourthBound
#print axioms lineSymCylinder_terminalFourth
end
end ASEP1D
