import ASEPActualPalmMarkedCylinderBracketLocalError
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedCylinderBracket (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):ActualPalmMarkedRealTimePath→ℝ:=
  actualPalmMarkedAdaptedSupIntegral (actualPalmMarkedCylinderBracketObs ρ p V g) t

theorem actualPalmMarkedCylinderBracketExactAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmMarkedCylinderBracket ρ p V g t a=actualPalmMarkedSupIntegrated (actualPalmMarkedCylinderBracketObs ρ p V g) 0 t a:=
  actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE ρ hρ hρ1 p hp hpos _ _

theorem actualPalmMarkedCylinderBracketIntegrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    Integrable (actualPalmMarkedCylinderBracket ρ p V g t) (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  apply (actualPalmMarkedSupIntegratedIntegrable μ (actualPalmMarkedCylinderBracketObs ρ p V g) 0 t).congr
  filter_upwards [actualPalmMarkedCylinderBracketExactAE ρ hρ hρ1 p hp hpos V g] with a ha
  exact (ha t).symm

def actualPalmMarkedCylinderSquareMinusBracket (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  actualPalmMarkedEnvMartingale ρ p V g t a^2-actualPalmMarkedCylinderBracket ρ p V g t a

theorem actualPalmMarkedCylinderSquareMinusBracketIncrement (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (s d:NNReal) (B:Set ActualPalmMarkedRealTimePath) (hB:@MeasurableSet _ (actualPalmMarkedNaturalPast s) B):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    (∫a in B,actualPalmMarkedCylinderSquareMinusBracket ρ p V g (s+d) a ∂μ)-
    (∫a in B,actualPalmMarkedCylinderSquareMinusBracket ρ p V g s a ∂μ)=
    (∫a in B,(actualPalmMarkedEnvDynkinIncrement ρ p V g s d a)^2 ∂μ)-
    (∫a in B,actualPalmMarkedSupIntegrated (actualPalmMarkedCylinderBracketObs ρ p V g) s d a ∂μ):=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let M:=actualPalmMarkedEnvMartingale ρ p V g s
  let N:=actualPalmMarkedEnvMartingale ρ p V g (s+d)
  let I:=actualPalmMarkedEnvDynkinIncrement ρ p V g s d
  let C:=actualPalmMarkedCylinderBracket ρ p V g s
  let D:=actualPalmMarkedCylinderBracket ρ p V g (s+d)
  let H:=actualPalmMarkedSupIntegrated (actualPalmMarkedCylinderBracketObs ρ p V g) s d
  have hM:=actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g s
  have hN:=actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g (s+d)
  have hI:MemLp I 2 μ:=((hN.sub hM)).ae_eq (by
    filter_upwards [actualPalmMarkedEnvMartingaleIncrementAE ρ hρ hρ1 p hp hpos V g] with a ha
    exact ha s d)
  have hC:=actualPalmMarkedCylinderBracketIntegrable ρ hρ hρ1 p hp hpos V g s
  have hD:=actualPalmMarkedCylinderBracketIntegrable ρ hρ hρ1 p hp hpos V g (s+d)
  have hH:=actualPalmMarkedSupIntegratedIntegrable μ (actualPalmMarkedCylinderBracketObs ρ p V g) s d
  have hx:=actualPalmBoundedPastMultiplierLocalizedZero (actualPalmMarkedNaturalPastLE s) μ I
    (actualPalmMarkedEnvDynkinIncrementIntegrable μ ρ p V g s d)
    (actualPalmMarkedNaturalPastEnvDynkin ρ hρ hρ1 p hp hpos V g hg s d) M
    (actualPalmMarkedEnvMartingaleAdapted ρ p V g s)
    (2*‖actualPalmMarkedEnvCylinder ρ V g‖+(s:ℝ)*‖actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)‖)
    (by positivity) (by filter_upwards [actualPalmMarkedEnvMartingaleBoundAE ρ hρ hρ1 p hp hpos V g] with a ha;exact ha s) B hB
  have hMI:Integrable (fun a=>M a*I a) μ:=hM.integrable_mul hI
  have hM2:Integrable (fun a=>M a^2) μ:=(memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mp hM
  have hN2:Integrable (fun a=>N a^2) μ:=(memLp_two_iff_integrable_sq hN.aestronglyMeasurable).mp hN
  have hI2:Integrable (fun a=>I a^2) μ:=(memLp_two_iff_integrable_sq hI.aestronglyMeasurable).mp hI
  change (∫a in B,N a^2-D a ∂μ)-(∫a in B,M a^2-C a ∂μ)=(∫a in B,I a^2 ∂μ)-(∫a in B,H a ∂μ)
  have hND:Integrable (fun a=>N a^2-D a) (μ.restrict B):=(hN2.sub hD).integrableOn
  have hMC:Integrable (fun a=>M a^2-C a) (μ.restrict B):=(hM2.sub hC).integrableOn
  rw [←integral_sub hND hMC]
  have he:(fun a=>(N a^2-D a)-(M a^2-C a))=ᵐ[μ.restrict B] (fun a=>I a^2-H a+2*(M a*I a)):=by
    apply ae_restrict_of_ae
    filter_upwards [actualPalmMarkedEnvMartingaleIncrementAE ρ hρ hρ1 p hp hpos V g,
      actualPalmMarkedCylinderBracketExactAE ρ hρ hρ1 p hp hpos V g] with a ha hb
    have h1:N a-M a=I a:=ha s d
    have h2:D a-C a=H a:=by
      unfold D C H
      rw [hb (s+d),hb s,←actualPalmMarkedSupIntegratedAdd _ s d a]
      ring
    rw [show N a=M a+I a by linarith,show D a=C a+H a by linarith]
    ring
  have hIH:Integrable (fun a=>I a^2-H a) (μ.restrict B):=(hI2.sub hH).integrableOn
  rw [integral_congr_ae he,integral_add hIH (hMI.const_mul 2).integrableOn,
    integral_sub hI2.integrableOn hH.integrableOn,integral_const_mul,hx,mul_zero,add_zero]

#print axioms actualPalmMarkedCylinderBracketExactAE
#print axioms actualPalmMarkedCylinderBracketIntegrable
#print axioms actualPalmMarkedCylinderSquareMinusBracketIncrement
end
end ASEPTwoPin
