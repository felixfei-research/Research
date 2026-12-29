import ASEPActualPalmMarkedMixedBracketLocalError
import ASEPActualPalmMarkedL2LocalizedMultiplier
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedMixedBracket (ρ:ℝ) (p:Fin 4→ℝ) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):ActualPalmMarkedRealTimePath→ℝ:=
  actualPalmMarkedAdaptedSupIntegral (actualPalmMarkedMixedBracketObs ρ p i V g) t

theorem actualPalmMarkedMixedBracketExactAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmMarkedMixedBracket ρ p i V g t a=actualPalmMarkedSupIntegrated (actualPalmMarkedMixedBracketObs ρ p i V g) 0 t a:=
  actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE ρ hρ hρ1 p hp hpos _ _

theorem actualPalmMarkedMixedBracketIntegrable (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    Integrable (actualPalmMarkedMixedBracket ρ p i V g t) (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  apply (actualPalmMarkedSupIntegratedIntegrable μ (actualPalmMarkedMixedBracketObs ρ p i V g) 0 t).congr
  filter_upwards [actualPalmMarkedMixedBracketExactAE ρ hρ hρ1 p hp hpos i V g] with a ha
  exact (ha t).symm

def actualPalmMarkedMixedProductMinusBracket (ρ:ℝ) (p:Fin 4→ℝ) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  actualPalmMarkedCompensatedCount p i t a*actualPalmMarkedEnvMartingale ρ p V g t a-actualPalmMarkedMixedBracket ρ p i V g t a

theorem actualPalmMarkedMixedProductMinusBracketIncrement (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (s d:NNReal) (B:Set ActualPalmMarkedRealTimePath) (hB:@MeasurableSet _ (actualPalmMarkedNaturalPast s) B):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    (∫a in B,actualPalmMarkedMixedProductMinusBracket ρ p i V g (s+d) a ∂μ)-
    (∫a in B,actualPalmMarkedMixedProductMinusBracket ρ p i V g s a ∂μ)=
    (∫a in B,actualPalmMarkedCompensatedIncrement p i s d a*actualPalmMarkedEnvDynkinIncrement ρ p V g s d a ∂μ)-
    (∫a in B,actualPalmMarkedSupIntegrated (actualPalmMarkedMixedBracketObs ρ p i V g) s d a ∂μ):=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let M:=actualPalmMarkedCompensatedCount p i s
  let N:=actualPalmMarkedEnvMartingale ρ p V g s
  let M':=actualPalmMarkedCompensatedCount p i (s+d)
  let N':=actualPalmMarkedEnvMartingale ρ p V g (s+d)
  let C:=actualPalmMarkedMixedBracket ρ p i V g s
  let D:=actualPalmMarkedMixedBracket ρ p i V g (s+d)
  let H:=actualPalmMarkedSupIntegrated (actualPalmMarkedMixedBracketObs ρ p i V g) s d
  have hM:=actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i s
  have hN:=actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g s
  have hM':=actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i (s+d)
  have hN':=actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g (s+d)
  have hC:=actualPalmMarkedMixedBracketIntegrable ρ hρ hρ1 p hp hpos i V g s
  have hD:=actualPalmMarkedMixedBracketIntegrable ρ hρ hρ1 p hp hpos i V g (s+d)
  have hMI:Integrable (fun a=>M' a-M a) μ:=(actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos i _).sub (actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos i _)
  have hNI:Integrable (fun a=>N' a-N a) μ:=(actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g _).sub (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g _)
  have hM0 (A:Set ActualPalmMarkedRealTimePath) (hA:@MeasurableSet _ (actualPalmMarkedNaturalPast s) A):(∫a in A,M' a-M a ∂μ)=0:=by
    rw [integral_sub (actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos i _).integrableOn (actualPalmMarkedCompensatedCountIntegrable ρ hρ hρ1 p hp hpos i _).integrableOn]
    exact sub_eq_zero.mpr ((actualPalmMarkedCompensatedCountMartingale ρ hρ hρ1 p hp hpos i).2.2 s (s+d) (le_add_of_nonneg_right (zero_le _)) A hA)
  have hN0 (A:Set ActualPalmMarkedRealTimePath) (hA:@MeasurableSet _ (actualPalmMarkedNaturalPast s) A):(∫a in A,N' a-N a ∂μ)=0:=by
    rw [integral_sub (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g _).integrableOn (actualPalmMarkedEnvMartingaleIntegrable ρ hρ hρ1 p hp hpos V g _).integrableOn]
    exact sub_eq_zero.mpr ((actualPalmMarkedEnvCylinderMartingale ρ hρ hρ1 p hp hpos V g hg).2.2 s (s+d) (le_add_of_nonneg_right (zero_le _)) A hA)
  have H1:=actualPalmLocalizedMartingaleProductIncrement (actualPalmMarkedNaturalPastLE s) μ M N M' N' hM hN hM' hN'
    (actualPalmMarkedCompensatedCountAdapted p i s) (actualPalmMarkedEnvMartingaleAdapted ρ p V g s) hMI hNI hM0 hN0 B hB
  have H2:(∫a in B,D a ∂μ)-(∫a in B,C a ∂μ)=∫a in B,H a ∂μ:=by
    rw [←integral_sub hD.integrableOn hC.integrableOn]
    apply integral_congr_ae
    apply ae_restrict_of_ae
    filter_upwards [actualPalmMarkedMixedBracketExactAE ρ hρ hρ1 p hp hpos i V g] with a ha
    change D a-C a=H a
    unfold D C H
    rw [ha (s+d),ha s,←actualPalmMarkedSupIntegratedAdd _ s d a]
    ring
  have H3:(∫a in B,(M' a-M a)*(N' a-N a) ∂μ)=∫a in B,actualPalmMarkedCompensatedIncrement p i s d a*actualPalmMarkedEnvDynkinIncrement ρ p V g s d a ∂μ:=by
    apply integral_congr_ae
    apply ae_restrict_of_ae
    filter_upwards [actualPalmMarkedCompensatedCountIncrementAE ρ hρ hρ1 p hp hpos i s d,actualPalmMarkedEnvMartingaleIncrementAE ρ hρ hρ1 p hp hpos V g] with a h1 h2
    change M' a-M a=actualPalmMarkedCompensatedIncrement p i s d a at h1
    change (M' a-M a)*(N' a-N a)=_
    rw [h1,h2 s d]
  change (∫a in B,M' a*N' a-D a ∂μ)-(∫a in B,M a*N a-C a ∂μ)=_
  have hMN':Integrable (fun a=>M' a*N' a) (μ.restrict B):=(hM'.integrable_mul hN').integrableOn
  have hMN:Integrable (fun a=>M a*N a) (μ.restrict B):=(hM.integrable_mul hN).integrableOn
  have hD':Integrable D (μ.restrict B):=hD.integrableOn
  have hC':Integrable C (μ.restrict B):=hC.integrableOn
  rw [integral_sub hMN' hD',integral_sub hMN hC']
  change _=(∫a in B,actualPalmMarkedCompensatedIncrement p i s d a*actualPalmMarkedEnvDynkinIncrement ρ p V g s d a ∂μ)-(∫a in B,H a ∂μ)
  linarith only [H1,H2,H3]

#print axioms actualPalmMarkedMixedBracketExactAE
#print axioms actualPalmMarkedMixedBracketIntegrable
#print axioms actualPalmMarkedMixedProductMinusBracketIncrement
end
end ASEPTwoPin
