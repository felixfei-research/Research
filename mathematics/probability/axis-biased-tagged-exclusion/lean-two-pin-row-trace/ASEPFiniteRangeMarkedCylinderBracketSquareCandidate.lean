import ASEPFiniteRangeMarkedCylinderBracketLocalError
import ASEPActualPalmMarkedCylinderBracketSquareCandidate
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def asepFiniteRangeMarkedCylinderBracket (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):(ASEPFiniteRangeMarkedRealTimePath D)→ℝ:=
  asepFiniteRangeMarkedAdaptedSupIntegral D (asepFiniteRangeMarkedCylinderBracketObs D ρ p V g) t

theorem asepFiniteRangeMarkedCylinderBracketExactAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeMarkedCylinderBracket D ρ p V g t a=asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedCylinderBracketObs D ρ p V g) 0 t a:=
  asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos _ _

theorem asepFiniteRangeMarkedCylinderBracketIntegrable (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    Integrable (asepFiniteRangeMarkedCylinderBracket D ρ p V g t) (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  apply (asepFiniteRangeMarkedSupIntegratedIntegrable D μ (asepFiniteRangeMarkedCylinderBracketObs D ρ p V g) 0 t).congr
  filter_upwards [asepFiniteRangeMarkedCylinderBracketExactAE D ρ hρ hρ1 p hp hpos V g] with a ha
  exact (ha t).symm

def asepFiniteRangeMarkedCylinderSquareMinusBracket (D:Finset Site) (ρ:ℝ) (p:Site→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  asepFiniteRangeMarkedEnvMartingale D ρ p V g t a^2-asepFiniteRangeMarkedCylinderBracket D ρ p V g t a

theorem asepFiniteRangeMarkedCylinderSquareMinusBracketIncrement (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (s d:NNReal) (B:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hB:@MeasurableSet _ ((asepFiniteRangeMarkedNaturalPast D) s) B):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    (∫a in B,asepFiniteRangeMarkedCylinderSquareMinusBracket D ρ p V g (s+d) a ∂μ)-
    (∫a in B,asepFiniteRangeMarkedCylinderSquareMinusBracket D ρ p V g s a ∂μ)=
    (∫a in B,(asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a)^2 ∂μ)-
    (∫a in B,asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedCylinderBracketObs D ρ p V g) s d a ∂μ):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let M:=asepFiniteRangeMarkedEnvMartingale D ρ p V g s
  let N:=asepFiniteRangeMarkedEnvMartingale D ρ p V g (s+d)
  let I:=asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d
  let C:=asepFiniteRangeMarkedCylinderBracket D ρ p V g s
  let Q:=asepFiniteRangeMarkedCylinderBracket D ρ p V g (s+d)
  let H:=asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedCylinderBracketObs D ρ p V g) s d
  have hM:=asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g s
  have hN:=asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g (s+d)
  have hI:MemLp I 2 μ:=((hN.sub hM)).ae_eq (by
    filter_upwards [asepFiniteRangeMarkedEnvMartingaleIncrementAE D ρ hρ hρ1 p hp hpos V g] with a ha
    exact ha s d)
  have hC:=asepFiniteRangeMarkedCylinderBracketIntegrable D ρ hρ hρ1 p hp hpos V g s
  have hQ:=asepFiniteRangeMarkedCylinderBracketIntegrable D ρ hρ hρ1 p hp hpos V g (s+d)
  have hH:=asepFiniteRangeMarkedSupIntegratedIntegrable D μ (asepFiniteRangeMarkedCylinderBracketObs D ρ p V g) s d
  have hx:=actualPalmBoundedPastMultiplierLocalizedZero ((asepFiniteRangeMarkedNaturalPastLE D) s) μ I
    (asepFiniteRangeMarkedEnvDynkinIncrementIntegrable D μ ρ p V g s d)
    (asepFiniteRangeMarkedNaturalPastEnvDynkin D ρ hρ hρ1 p hp hpos V g hg s d) M
    (asepFiniteRangeMarkedEnvMartingaleAdapted D ρ p V g s)
    (2*‖asepFiniteRangeMarkedEnvCylinder D ρ V g‖+(s:ℝ)*‖asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)‖)
    (by positivity) (by filter_upwards [asepFiniteRangeMarkedEnvMartingaleBoundAE D ρ hρ hρ1 p hp hpos V g] with a ha;exact ha s) B hB
  have hMI:Integrable (fun a=>M a*I a) μ:=hM.integrable_mul hI
  have hM2:Integrable (fun a=>M a^2) μ:=(memLp_two_iff_integrable_sq hM.aestronglyMeasurable).mp hM
  have hN2:Integrable (fun a=>N a^2) μ:=(memLp_two_iff_integrable_sq hN.aestronglyMeasurable).mp hN
  have hI2:Integrable (fun a=>I a^2) μ:=(memLp_two_iff_integrable_sq hI.aestronglyMeasurable).mp hI
  change (∫a in B,N a^2-Q a ∂μ)-(∫a in B,M a^2-C a ∂μ)=(∫a in B,I a^2 ∂μ)-(∫a in B,H a ∂μ)
  have hND:Integrable (fun a=>N a^2-Q a) (μ.restrict B):=(hN2.sub hQ).integrableOn
  have hMC:Integrable (fun a=>M a^2-C a) (μ.restrict B):=(hM2.sub hC).integrableOn
  rw [←integral_sub hND hMC]
  have he:(fun a=>(N a^2-Q a)-(M a^2-C a))=ᵐ[μ.restrict B] (fun a=>I a^2-H a+2*(M a*I a)):=by
    apply ae_restrict_of_ae
    filter_upwards [asepFiniteRangeMarkedEnvMartingaleIncrementAE D ρ hρ hρ1 p hp hpos V g,
      asepFiniteRangeMarkedCylinderBracketExactAE D ρ hρ hρ1 p hp hpos V g] with a ha hb
    have h1:N a-M a=I a:=ha s d
    have h2:Q a-C a=H a:=by
      unfold Q C H
      rw [hb (s+d),hb s,←asepFiniteRangeMarkedSupIntegratedAdd D _ s d a]
      ring
    rw [show N a=M a+I a by linarith,show Q a=C a+H a by linarith]
    ring
  have hIH:Integrable (fun a=>I a^2-H a) (μ.restrict B):=(hI2.sub hH).integrableOn
  rw [integral_congr_ae he,integral_add hIH (hMI.const_mul 2).integrableOn,
    integral_sub hI2.integrableOn hH.integrableOn,integral_const_mul,hx,mul_zero,add_zero]

#print axioms asepFiniteRangeMarkedCylinderBracketExactAE
#print axioms asepFiniteRangeMarkedCylinderBracketIntegrable
#print axioms asepFiniteRangeMarkedCylinderSquareMinusBracketIncrement
end
end ASEPTwoPin
