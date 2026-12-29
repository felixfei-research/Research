import ASEPActualPalmPastMultiplierOrthogonality
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 10000000

theorem actualPalmMarkedEnvMartingaleOrthogonalIncrement (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V W:Finset Site) (g h:Finset Site→ℂ) (hH:∀B,¬B⊆W→h B=0) (s t:NNReal) (hst:s≤t):
    (∫a,actualPalmMarkedEnvMartingale ρ p V g s a*(actualPalmMarkedEnvMartingale ρ p W h t a-
        actualPalmMarkedEnvMartingale ρ p W h s a) ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=0:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let M:=actualPalmMarkedEnvMartingale ρ p V g s
  let N:=fun a=>actualPalmMarkedEnvMartingale ρ p W h t a-actualPalmMarkedEnvMartingale ρ p W h s a
  have hI:Integrable N μ:=(actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos W h t).sub
    (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos W h s)
  have h0:∀B:Set ActualPalmMarkedRealTimePath,@MeasurableSet _ (actualPalmMarkedNaturalPast s) B→∫a in B,N a ∂μ=0:=by
    intro B hB
    unfold N
    rw [integral_sub (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos W h t).integrableOn
      (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos W h s).integrableOn]
    exact sub_eq_zero.mpr ((actualPalmMarkedEnvCylinderMartingale ρ hρ hρ1 p hp hpos W h hH).2.2 s t hst B hB)
  apply actualPalmBoundedPastMultiplierZero (actualPalmMarkedNaturalPastLE s) μ N hI h0 M
    (actualPalmMarkedEnvMartingaleAdapted ρ p V g s)
    (2*‖actualPalmMarkedEnvCylinder ρ V g‖+(s:ℝ)*‖actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)‖)
    (by positivity)
  filter_upwards [actualPalmMarkedEnvMartingaleBoundAE ρ hρ hρ1 p hp hpos V g] with a ha
  exact ha s

theorem actualPalmMarkedEnvMartingaleEnergyAdd (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hG:∀B,¬B⊆V→g B=0) (s d:NNReal):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    (∫a,(actualPalmMarkedEnvMartingale ρ p V g (s+d) a)^2 ∂μ)=
    (∫a,(actualPalmMarkedEnvMartingale ρ p V g s a)^2 ∂μ)+
    ∫a,(actualPalmMarkedEnvDynkinIncrement ρ p V g s d a)^2 ∂μ:=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let M:=actualPalmMarkedEnvMartingale ρ p V g s
  let N:=actualPalmMarkedEnvMartingale ρ p V g (s+d)
  have hM:=actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g s
  have hN:=actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g (s+d)
  have hMN:=hN.sub hM
  have hSq:Integrable (fun a=>(N a-M a)^2) μ:=(memLp_two_iff_integrable_sq hMN.aestronglyMeasurable).mp hMN
  have hCross:Integrable (fun a=>M a*(N a-M a)) μ:=hM.integrable_mul hMN
  have Hcross:=actualPalmMarkedEnvMartingaleOrthogonalIncrement ρ hρ hρ1 p hp hpos V V g g hG s (s+d) (le_add_of_nonneg_right (zero_le _))
  change (∫a,M a*(N a-M a) ∂μ)=0 at Hcross
  have Hcov:(∫a,(N a-M a)^2 ∂μ)=(∫a,actualPalmMarkedEnvDynkinIncrement ρ p V g s d a^2 ∂μ):=by
    apply integral_congr_ae
    filter_upwards [actualPalmMarkedEnvMartingaleIncrementAE ρ hρ hρ1 p hp hpos V g] with a ha
    change (actualPalmMarkedEnvMartingale ρ p V g (s+d) a-actualPalmMarkedEnvMartingale ρ p V g s a)^2=_
    rw [ha s d]
  calc
    _=∫a,M a^2+(N a-M a)^2+2*(M a*(N a-M a)) ∂μ:=integral_congr_ae (Eventually.of_forall fun a=>by dsimp [N,M];ring)
    _=(∫a,M a^2 ∂μ)+(∫a,(N a-M a)^2 ∂μ)+2*(∫a,M a*(N a-M a) ∂μ):=by
      have hM2:Integrable (fun a=>M a^2) μ:=actualPalmMarkedEnvMartingaleSquareIntegrable ρ hρ hρ1 p hp hpos V g s
      have hsum:Integrable (fun a=>M a^2+(N a-M a)^2) μ:=hM2.add hSq
      rw [integral_add hsum (hCross.const_mul 2),integral_add hM2 hSq,integral_const_mul]
    _=_:=by rw [Hcross,mul_zero,add_zero,Hcov]

#print axioms actualPalmMarkedEnvMartingaleOrthogonalIncrement
#print axioms actualPalmMarkedEnvMartingaleEnergyAdd
end
end ASEPTwoPin
