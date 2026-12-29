import ASEPFiniteRangeMarkedEnvironmentMartingaleL2
import ASEPActualPalmPastMultiplierOrthogonality
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedEnvMartingaleOrthogonalIncrement (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V W:Finset Site) (g h:Finset Site→ℂ) (hH:∀B,¬B⊆W→h B=0) (s t:NNReal) (hst:s≤t):
    (∫a,asepFiniteRangeMarkedEnvMartingale D ρ p V g s a*(asepFiniteRangeMarkedEnvMartingale D ρ p W h t a-
        asepFiniteRangeMarkedEnvMartingale D ρ p W h s a) ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=0:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g s
  let N:=fun a=>asepFiniteRangeMarkedEnvMartingale D ρ p W h t a-asepFiniteRangeMarkedEnvMartingale D ρ p W h s a
  have hI:Integrable N μ:=(asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos W h t).sub
    (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos W h s)
  have h0:∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B→∫a in B,N a ∂μ=0:=by
    intro B hB
    unfold N
    rw [integral_sub (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos W h t).integrableOn
      (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos W h s).integrableOn]
    exact sub_eq_zero.mpr ((asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 p hp hpos W h hH).2.2 s t hst B hB)
  apply actualPalmBoundedPastMultiplierZero (asepFiniteRangeMarkedNaturalPastLE D s) μ N hI h0 M
    (asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p V g s)
    (2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖+(s:ℝ)*‖asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)‖)
    (by positivity)
  filter_upwards [asepFiniteRangeMarkedEnvMartingaleBoundAE D ρ hρ hρ1 p hp hpos V g] with a ha
  exact ha s

theorem asepFiniteRangeMarkedEnvMartingaleEnergyAdd (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (s d:NNReal):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    (∫a,(asepFiniteRangeMarkedEnvMartingale D ρ p V g (s+d) a)^2 ∂μ)=
    (∫a,(asepFiniteRangeMarkedEnvMartingale D ρ p V g s a)^2 ∂μ)+
    ∫a,(asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a)^2 ∂μ:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g s
  let N:=asepFiniteRangeMarkedEnvMartingale D ρ p V g (s+d)
  have hM:=asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g s
  have hN:=asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g (s+d)
  have hMN:=hN.sub hM
  have hSq:Integrable (fun a=>(N a-M a)^2) μ:=(memLp_two_iff_integrable_sq hMN.aestronglyMeasurable).mp hMN
  have hCross:Integrable (fun a=>M a*(N a-M a)) μ:=hM.integrable_mul hMN
  have Hcross:=asepFiniteRangeMarkedEnvMartingaleOrthogonalIncrement D ρ hρ hρ1 p hp hpos V V g g hG s (s+d) (le_add_of_nonneg_right (zero_le _))
  change (∫a,M a*(N a-M a) ∂μ)=0 at Hcross
  have Hcov:(∫a,(N a-M a)^2 ∂μ)=(∫a,asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a^2 ∂μ):=by
    apply integral_congr_ae
    filter_upwards [asepFiniteRangeMarkedEnvMartingaleIncrementAE D ρ hρ hρ1 p hp hpos V g] with a ha
    change (asepFiniteRangeMarkedEnvMartingale D ρ p V g (s+d) a-asepFiniteRangeMarkedEnvMartingale D ρ p V g s a)^2=_
    rw [ha s d]
  calc
    _=∫a,M a^2+(N a-M a)^2+2*(M a*(N a-M a)) ∂μ:=integral_congr_ae (Eventually.of_forall fun a=>by dsimp [N,M];ring)
    _=(∫a,M a^2 ∂μ)+(∫a,(N a-M a)^2 ∂μ)+2*(∫a,M a*(N a-M a) ∂μ):=by
      have hM2:Integrable (fun a=>M a^2) μ:=asepFiniteRangeMarkedEnvMartingaleSquareIntegrable D ρ hρ hρ1 p hp hpos V g s
      have hsum:Integrable (fun a=>M a^2+(N a-M a)^2) μ:=hM2.add hSq
      rw [integral_add hsum (hCross.const_mul 2),integral_add hM2 hSq,integral_const_mul]
    _=_:=by rw [Hcross,mul_zero,add_zero,Hcov]

#print axioms asepFiniteRangeMarkedEnvMartingaleOrthogonalIncrement
#print axioms asepFiniteRangeMarkedEnvMartingaleEnergyAdd
end
end ASEPTwoPin
