import ASEPFiniteRangeMarkedMixedBracketLocalError
import ASEPActualPalmMarkedL2LocalizedMultiplier
import ASEPActualPalmMarkedMixedBracketProductCandidate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedMixedBracket (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):(ASEPFiniteRangeMarkedRealTimePath D)→ℝ:=
  asepFiniteRangeMarkedAdaptedSupIntegral D (asepFiniteRangeMarkedMixedBracketObs D ρ p i V g) t

theorem asepFiniteRangeMarkedMixedBracketExactAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeMarkedMixedBracket D ρ p i V g t a=asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedMixedBracketObs D ρ p i V g) 0 t a:=
  asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos _ _

theorem asepFiniteRangeMarkedMixedBracketIntegrable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    Integrable (asepFiniteRangeMarkedMixedBracket D ρ p i V g t) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  apply (asepFiniteRangeMarkedSupIntegratedIntegrable D μ (asepFiniteRangeMarkedMixedBracketObs D ρ p i V g) 0 t).congr
  filter_upwards [asepFiniteRangeMarkedMixedBracketExactAE D ρ hρ hρ1 p hp hpos i V g] with a ha
  exact (ha t).symm

def asepFiniteRangeMarkedMixedProductMinusBracket (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  asepFiniteRangeMarkedCompensatedCount D p i t a*asepFiniteRangeMarkedEnvMartingale D ρ p V g t a-asepFiniteRangeMarkedMixedBracket D ρ p i V g t a

theorem asepFiniteRangeMarkedMixedProductMinusBracketIncrement (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (s d:NNReal) (B:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hB:@MeasurableSet _ ((asepFiniteRangeMarkedNaturalPast D) s) B):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    (∫a in B,asepFiniteRangeMarkedMixedProductMinusBracket D ρ p i V g (s+d) a ∂μ)-
    (∫a in B,asepFiniteRangeMarkedMixedProductMinusBracket D ρ p i V g s a ∂μ)=
    (∫a in B,asepFiniteRangeMarkedCompensatedIncrement D p i s d a*asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a ∂μ)-
    (∫a in B,asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedMixedBracketObs D ρ p i V g) s d a ∂μ):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedCompensatedCount D p i s
  let N:=asepFiniteRangeMarkedEnvMartingale D ρ p V g s
  let M':=asepFiniteRangeMarkedCompensatedCount D p i (s+d)
  let N':=asepFiniteRangeMarkedEnvMartingale D ρ p V g (s+d)
  let C:=asepFiniteRangeMarkedMixedBracket D ρ p i V g s
  let Q:=asepFiniteRangeMarkedMixedBracket D ρ p i V g (s+d)
  let H:=asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedMixedBracketObs D ρ p i V g) s d
  have hM:=asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i s
  have hN:=asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g s
  have hM':=asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i (s+d)
  have hN':=asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g (s+d)
  have hC:=asepFiniteRangeMarkedMixedBracketIntegrable D ρ hρ hρ1 p hp hpos i V g s
  have hD:=asepFiniteRangeMarkedMixedBracketIntegrable D ρ hρ hρ1 p hp hpos i V g (s+d)
  have hMI:Integrable (fun a=>M' a-M a) μ:=(asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp i _).sub (asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp i _)
  have hNI:Integrable (fun a=>N' a-N a) μ:=(asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g _).sub (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g _)
  have hM0 (A:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hA:@MeasurableSet _ ((asepFiniteRangeMarkedNaturalPast D) s) A):(∫a in A,M' a-M a ∂μ)=0:=by
    rw [integral_sub (asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp i _).integrableOn (asepFiniteRangeMarkedCompensatedCountIntegrable D ρ hρ hρ1 p hp i _).integrableOn]
    exact sub_eq_zero.mpr ((asepFiniteRangeMarkedCompensatedCountMartingale D ρ hρ hρ1 p hp i).2.2 s (s+d) (le_add_of_nonneg_right (zero_le _)) A hA)
  have hN0 (A:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hA:@MeasurableSet _ ((asepFiniteRangeMarkedNaturalPast D) s) A):(∫a in A,N' a-N a ∂μ)=0:=by
    rw [integral_sub (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g _).integrableOn (asepFiniteRangeMarkedEnvMartingaleIntegrable D ρ hρ hρ1 p hp hpos V g _).integrableOn]
    exact sub_eq_zero.mpr ((asepFiniteRangeMarkedEnvCylinderMartingale D ρ hρ hρ1 p hp hpos V g hg).2.2 s (s+d) (le_add_of_nonneg_right (zero_le _)) A hA)
  have H1:=actualPalmLocalizedMartingaleProductIncrement ((asepFiniteRangeMarkedNaturalPastLE D) s) μ M N M' N' hM hN hM' hN'
    (asepFiniteRangeMarkedCompensatedCountAdapted D p i s) (asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p V g s) hMI hNI hM0 hN0 B hB
  have H2:(∫a in B,Q a ∂μ)-(∫a in B,C a ∂μ)=∫a in B,H a ∂μ:=by
    rw [←integral_sub hD.integrableOn hC.integrableOn]
    apply integral_congr_ae
    apply ae_restrict_of_ae
    filter_upwards [asepFiniteRangeMarkedMixedBracketExactAE D ρ hρ hρ1 p hp hpos i V g] with a ha
    change Q a-C a=H a
    unfold Q C H
    rw [ha (s+d),ha s,←asepFiniteRangeMarkedSupIntegratedAdd D _ s d a]
    ring
  have H3:(∫a in B,(M' a-M a)*(N' a-N a) ∂μ)=∫a in B,asepFiniteRangeMarkedCompensatedIncrement D p i s d a*asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a ∂μ:=by
    apply integral_congr_ae
    apply ae_restrict_of_ae
    filter_upwards [asepFiniteRangeMarkedCompensatedCountIncrementAE D ρ hρ hρ1 p hp i s d,asepFiniteRangeMarkedEnvMartingaleIncrementAE D ρ hρ hρ1 p hp hpos V g] with a h1 h2
    change M' a-M a=asepFiniteRangeMarkedCompensatedIncrement D p i s d a at h1
    change (M' a-M a)*(N' a-N a)=_
    rw [h1,h2 s d]
  change (∫a in B,M' a*N' a-Q a ∂μ)-(∫a in B,M a*N a-C a ∂μ)=_
  have hMN':Integrable (fun a=>M' a*N' a) (μ.restrict B):=(hM'.integrable_mul hN').integrableOn
  have hMN:Integrable (fun a=>M a*N a) (μ.restrict B):=(hM.integrable_mul hN).integrableOn
  have hD':Integrable Q (μ.restrict B):=hD.integrableOn
  have hC':Integrable C (μ.restrict B):=hC.integrableOn
  rw [integral_sub hMN' hD',integral_sub hMN hC']
  change _=(∫a in B,asepFiniteRangeMarkedCompensatedIncrement D p i s d a*asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a ∂μ)-(∫a in B,H a ∂μ)
  linarith only [H1,H2,H3]

#print axioms asepFiniteRangeMarkedMixedBracketExactAE
#print axioms asepFiniteRangeMarkedMixedBracketIntegrable
#print axioms asepFiniteRangeMarkedMixedProductMinusBracketIncrement
end
end ASEPTwoPin
