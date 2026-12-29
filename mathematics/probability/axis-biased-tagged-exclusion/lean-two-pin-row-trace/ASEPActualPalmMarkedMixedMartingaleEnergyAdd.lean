import ASEPActualPalmPastL2MultiplierOrthogonality
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedMixedRawPastEnvIncrementZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0)
    (s t:NNReal) (hst:s≤t):
    (∫a,actualPalmMarkedCompensatedCount p i s a*(actualPalmMarkedEnvMartingale ρ p V g t a-actualPalmMarkedEnvMartingale ρ p V g s a)
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=0:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let M:=actualPalmMarkedCompensatedCount p i s
  let N:=fun a=>actualPalmMarkedEnvMartingale ρ p V g t a-actualPalmMarkedEnvMartingale ρ p V g s a
  have hI:Integrable N μ:=(actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g t).sub
    (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g s)
  have h0:∀B:Set ActualPalmMarkedRealTimePath,@MeasurableSet _ (actualPalmMarkedNaturalPast s) B→∫a in B,N a ∂μ=0:=by
    intro B hB
    unfold N
    rw [integral_sub (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g t).integrableOn
      (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g s).integrableOn]
    exact sub_eq_zero.mpr ((actualPalmMarkedEnvCylinderMartingale ρ hρ hρ1 p hp hpos V g hG).2.2 s t hst B hB)
  exact actualPalmIntegrablePastMultiplierZero (actualPalmMarkedNaturalPastLE s) μ N hI h0 M
    (actualPalmMarkedCompensatedCountAdapted p i s) ((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i s).integrable_mul
      ((actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g t).sub (actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g s)))

theorem actualPalmMarkedMixedEnvPastRawIncrementZero (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ)
    (s t:NNReal) (hst:s≤t):
    (∫a,actualPalmMarkedEnvMartingale ρ p V g s a*(actualPalmMarkedCompensatedCount p i t a-actualPalmMarkedCompensatedCount p i s a)
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=0:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let M:=actualPalmMarkedEnvMartingale ρ p V g s
  let N:=fun a=>actualPalmMarkedCompensatedCount p i t a-actualPalmMarkedCompensatedCount p i s a
  have hI:Integrable N μ:=(actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos i t).sub
    (actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos i s)
  have h0:∀B:Set ActualPalmMarkedRealTimePath,@MeasurableSet _ (actualPalmMarkedNaturalPast s) B→∫a in B,N a ∂μ=0:=by
    intro B hB
    unfold N
    rw [integral_sub (actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos i t).integrableOn
      (actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos i s).integrableOn]
    exact sub_eq_zero.mpr ((actualPalmMarkedCompensatedCountMartingale ρ hρ hρ1 p hp hpos i).2.2 s t hst B hB)
  exact actualPalmIntegrablePastMultiplierZero (actualPalmMarkedNaturalPastLE s) μ N hI h0 M
    (actualPalmMarkedEnvMartingaleAdapted ρ p V g s) ((actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g s).integrable_mul
      ((actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i t).sub (actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i s)))

theorem actualPalmMarkedMixedMartingaleEnergyAdd (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (s d:NNReal):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    (∫a,actualPalmMarkedCompensatedCount p i (s+d) a*actualPalmMarkedEnvMartingale ρ p V g (s+d) a ∂μ)=
    (∫a,actualPalmMarkedCompensatedCount p i s a*actualPalmMarkedEnvMartingale ρ p V g s a ∂μ)+
    ∫a,actualPalmMarkedCompensatedIncrement p i s d a*actualPalmMarkedEnvDynkinIncrement ρ p V g s d a ∂μ:=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let M:=actualPalmMarkedCompensatedCount p i s
  let N:=actualPalmMarkedEnvMartingale ρ p V g s
  let M':=actualPalmMarkedCompensatedCount p i (s+d)
  let N':=actualPalmMarkedEnvMartingale ρ p V g (s+d)
  have hM:=actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i s
  have hN:=actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g s
  have hM':=actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i (s+d)
  have hN':=actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g (s+d)
  have hMN:Integrable (fun a=>M a*N a) μ:=hM.integrable_mul hN
  have h1:Integrable (fun a=>M a*(N' a-N a)) μ:=hM.integrable_mul (hN'.sub hN)
  have h2:Integrable (fun a=>N a*(M' a-M a)) μ:=hN.integrable_mul (hM'.sub hM)
  have h3:Integrable (fun a=>(M' a-M a)*(N' a-N a)) μ:=(hM'.sub hM).integrable_mul (hN'.sub hN)
  have H1:=actualPalmMarkedMixedRawPastEnvIncrementZero ρ hρ hρ1 p hp hpos i V g hG s (s+d) (le_add_of_nonneg_right (zero_le _))
  have H2:=actualPalmMarkedMixedEnvPastRawIncrementZero ρ hρ hρ1 p hp hpos i V g s (s+d) (le_add_of_nonneg_right (zero_le _))
  change (∫a,M a*(N' a-N a) ∂μ)=0 at H1
  change (∫a,N a*(M' a-M a) ∂μ)=0 at H2
  have H3:(∫a,(M' a-M a)*(N' a-N a) ∂μ)=(∫a,actualPalmMarkedCompensatedIncrement p i s d a*actualPalmMarkedEnvDynkinIncrement ρ p V g s d a ∂μ):=by
    apply integral_congr_ae
    filter_upwards [actualPalmMarkedCompensatedCountIncrementAE ρ hρ hρ1 p hp hpos i s d,
      actualPalmMarkedEnvMartingaleIncrementAE ρ hρ hρ1 p hp hpos V g] with a h1 h2
    change M' a-M a=actualPalmMarkedCompensatedIncrement p i s d a at h1
    change (M' a-M a)*(actualPalmMarkedEnvMartingale ρ p V g (s+d) a-actualPalmMarkedEnvMartingale ρ p V g s a)=_
    rw [h1,h2 s d]
  calc
    _=∫a,M a*N a+M a*(N' a-N a)+N a*(M' a-M a)+(M' a-M a)*(N' a-N a) ∂μ:=integral_congr_ae (Eventually.of_forall fun a=>by dsimp [M,N,M',N'];ring)
    _=(∫a,M a*N a ∂μ)+(∫a,M a*(N' a-N a) ∂μ)+(∫a,N a*(M' a-M a) ∂μ)+(∫a,(M' a-M a)*(N' a-N a) ∂μ):=by
      have Hsum:Integrable (fun a=>M a*N a+M a*(N' a-N a)) μ:=hMN.add h1
      have Hsum':Integrable (fun a=>M a*N a+M a*(N' a-N a)+N a*(M' a-M a)) μ:=Hsum.add h2
      rw [integral_add Hsum' h3,integral_add Hsum h2,integral_add hMN h1]
    _=_:=by rw [H1,H2,add_zero,add_zero,H3]

#print axioms actualPalmMarkedMixedRawPastEnvIncrementZero
#print axioms actualPalmMarkedMixedEnvPastRawIncrementZero
#print axioms actualPalmMarkedMixedMartingaleEnergyAdd
end
end ASEPTwoPin
