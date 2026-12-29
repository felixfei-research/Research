import ASEPFiniteRangeMarkedMixedRawEndpointEnergy
import ASEPActualPalmPastL2MultiplierOrthogonality
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem asepFiniteRangeMarkedMixedRawPastEnvIncrementZero (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (s t:NNReal) (hst:s≤t):
    (∫a,asepFiniteRangeMarkedCompensatedCount D p i s a*(asepFiniteRangeMarkedEnvMartingale D ρ p V g t a-asepFiniteRangeMarkedEnvMartingale D ρ p V g s a)
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=0:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedCompensatedCount D p i s
  let N:=fun a=>asepFiniteRangeMarkedEnvMartingale D ρ p V g t a-asepFiniteRangeMarkedEnvMartingale D ρ p V g s a
  have hI:Integrable N μ:=(asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g t).sub
    (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g s)
  have h0:∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B→∫a in B,N a ∂μ=0:=by
    intro B hB
    unfold N
    rw [integral_sub (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g t).integrableOn
      (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g s).integrableOn]
    exact sub_eq_zero.mpr ((asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 p hp hpos V g hG).2.2 s t hst B hB)
  exact actualPalmIntegrablePastMultiplierZero (asepFiniteRangeMarkedNaturalPastLE D s) μ N hI h0 M
    (asepFiniteRangeMarkedCompensatedCountAdapted D p i s) ((asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i s).integrable_mul
      ((asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g t).sub (asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g s)))

theorem asepFiniteRangeMarkedMixedEnvPastRawIncrementZero (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ)
    (s t:NNReal) (hst:s≤t):
    (∫a,asepFiniteRangeMarkedEnvMartingale D ρ p V g s a*(asepFiniteRangeMarkedCompensatedCount D p i t a-asepFiniteRangeMarkedCompensatedCount D p i s a)
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=0:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g s
  let N:=fun a=>asepFiniteRangeMarkedCompensatedCount D p i t a-asepFiniteRangeMarkedCompensatedCount D p i s a
  have hI:Integrable N μ:=(asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp i t).sub
    (asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp i s)
  have h0:∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),@MeasurableSet _ (asepFiniteRangeMarkedNaturalPast D s) B→∫a in B,N a ∂μ=0:=by
    intro B hB
    unfold N
    rw [integral_sub (asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp i t).integrableOn
      (asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp i s).integrableOn]
    exact sub_eq_zero.mpr ((asepFiniteRangeMarkedCompensatedCountMartingale D ρ hρ hρ1 p hp i).2.2 s t hst B hB)
  exact actualPalmIntegrablePastMultiplierZero (asepFiniteRangeMarkedNaturalPastLE D s) μ N hI h0 M
    (asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p V g s) ((asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g s).integrable_mul
      ((asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i t).sub (asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i s)))

theorem asepFiniteRangeMarkedMixedMartingaleEnergyAdd (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (s d:NNReal):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    (∫a,asepFiniteRangeMarkedCompensatedCount D p i (s+d) a*asepFiniteRangeMarkedEnvMartingale D ρ p V g (s+d) a ∂μ)=
    (∫a,asepFiniteRangeMarkedCompensatedCount D p i s a*asepFiniteRangeMarkedEnvMartingale D ρ p V g s a ∂μ)+
    ∫a,asepFiniteRangeMarkedCompensatedIncrement D p i s d a*asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a ∂μ:=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedCompensatedCount D p i s
  let N:=asepFiniteRangeMarkedEnvMartingale D ρ p V g s
  let M':=asepFiniteRangeMarkedCompensatedCount D p i (s+d)
  let N':=asepFiniteRangeMarkedEnvMartingale D ρ p V g (s+d)
  have hM:=asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i s
  have hN:=asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g s
  have hM':=asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i (s+d)
  have hN':=asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g (s+d)
  have hMN:Integrable (fun a=>M a*N a) μ:=hM.integrable_mul hN
  have h1:Integrable (fun a=>M a*(N' a-N a)) μ:=hM.integrable_mul (hN'.sub hN)
  have h2:Integrable (fun a=>N a*(M' a-M a)) μ:=hN.integrable_mul (hM'.sub hM)
  have h3:Integrable (fun a=>(M' a-M a)*(N' a-N a)) μ:=(hM'.sub hM).integrable_mul (hN'.sub hN)
  have H1:=asepFiniteRangeMarkedMixedRawPastEnvIncrementZero D ρ hρ hρ1 p hp hpos i V g hG s (s+d) (le_add_of_nonneg_right (zero_le _))
  have H2:=asepFiniteRangeMarkedMixedEnvPastRawIncrementZero D ρ hρ hρ1 p hp hpos i V g s (s+d) (le_add_of_nonneg_right (zero_le _))
  change (∫a,M a*(N' a-N a) ∂μ)=0 at H1
  change (∫a,N a*(M' a-M a) ∂μ)=0 at H2
  have H3:(∫a,(M' a-M a)*(N' a-N a) ∂μ)=(∫a,asepFiniteRangeMarkedCompensatedIncrement D p i s d a*asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a ∂μ):=by
    apply integral_congr_ae
    filter_upwards [asepFiniteRangeMarkedCompensatedCountIncrementAE D ρ hρ hρ1 p hp i s d,
      asepFiniteRangeMarkedEnvMartingaleIncrementAE D ρ hρ hρ1 p hp hpos V g] with a h1 h2
    change M' a-M a=asepFiniteRangeMarkedCompensatedIncrement D p i s d a at h1
    change (M' a-M a)*(asepFiniteRangeMarkedEnvMartingale D ρ p V g (s+d) a-asepFiniteRangeMarkedEnvMartingale D ρ p V g s a)=_
    rw [h1,h2 s d]
  calc
    _=∫a,M a*N a+M a*(N' a-N a)+N a*(M' a-M a)+(M' a-M a)*(N' a-N a) ∂μ:=integral_congr_ae (Eventually.of_forall fun a=>by dsimp [M,N,M',N'];ring)
    _=(∫a,M a*N a ∂μ)+(∫a,M a*(N' a-N a) ∂μ)+(∫a,N a*(M' a-M a) ∂μ)+(∫a,(M' a-M a)*(N' a-N a) ∂μ):=by
      have Hsum:Integrable (fun a=>M a*N a+M a*(N' a-N a)) μ:=hMN.add h1
      have Hsum':Integrable (fun a=>M a*N a+M a*(N' a-N a)+N a*(M' a-M a)) μ:=Hsum.add h2
      rw [integral_add Hsum' h3,integral_add Hsum h2,integral_add hMN h1]
    _=_:=by rw [H1,H2,add_zero,add_zero,H3]

#print axioms asepFiniteRangeMarkedMixedRawPastEnvIncrementZero
#print axioms asepFiniteRangeMarkedMixedEnvPastRawIncrementZero
#print axioms asepFiniteRangeMarkedMixedMartingaleEnergyAdd
end
end ASEPTwoPin
