import ASEPFiniteRangeMarkedWeightedCorrectedBracketObs
import ASEPFiniteRangeMarkedWeightedRawCovariance
import ASEPFiniteRangeMarkedWeightedMixedArrowEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedWeightedRawMartingaleL2 (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (T:NNReal):
    MemLp (asepFiniteRangeMarkedWeightedRawMartingale D p k T) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
  let f:=fun i:{z:Site // z∈D}=>fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>k i*asepFiniteRangeMarkedCompensatedCount D p i T a
  have hI:∀i,MemLp (f i) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=fun i=>(asepFiniteRangeMarkedCompensatedCountL2 D ρ hρ hρ1 p hp i T).const_mul _
  have hS:∀S:Finset {z:Site // z∈D},MemLp (fun a=>∑i∈S,f i a) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simp
    | insert i S hi ih=>simp_rw [Finset.sum_insert hi];exact (hI i).add ih
  exact hS Finset.univ

theorem asepFiniteRangeMarkedWeightedCorrectedCylinderL2 (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    MemLp (asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g t) 2 (asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp):=
  (asepFiniteRangeMarkedWeightedRawMartingaleL2 D ρ hρ hρ1 p hp hpos k t).add (asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g t)

theorem asepFiniteRangeMarkedWeightedCorrectedCylinderSquareMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (t:NNReal):
    (∫a,(asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g t a)^2 ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)=
      (t:ℝ)*‖asepFiniteRangeWeightedRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  let R:=asepFiniteRangeMarkedWeightedRawMartingale D p k t
  let F:=asepFiniteRangeMarkedEnvMartingale D ρ p V g t
  let A:=asepFiniteRangeWeightedRawTagArrowField ρ D p k
  let G:=asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)
  have hR2:=asepFiniteRangeMarkedWeightedRawMartingaleL2 D ρ hρ hρ1 p hp hpos k t
  have hF2:=asepFiniteRangeMarkedEnvMartingaleL2 D ρ hρ hρ1 p hp hpos V g t
  have hRR:Integrable (fun a=>R a*R a) μ:=hR2.integrable_mul hR2
  have hFF:Integrable (fun a=>F a*F a) μ:=hF2.integrable_mul hF2
  have hRF:Integrable (fun a=>R a*F a) μ:=hR2.integrable_mul hF2
  change (∫a,(R a+F a)^2 ∂μ)=(t:ℝ)*‖A+G‖^2
  simp_rw [show ∀a,(R a+F a)^2=(R a*R a+2*(R a*F a))+F a*F a by intro a;ring]
  have hRF2:Integrable (fun a=>2*(R a*F a)) μ:=hRF.const_mul 2
  have hRR2:Integrable (fun a=>R a*R a+2*(R a*F a)) μ:=hRR.add hRF2
  rw [integral_add hRR2 hFF,integral_add hRR hRF2,integral_const_mul]
  have HR: (∫a,R a*R a ∂μ)=(t:ℝ)*(inner ℂ A A).re:=asepFiniteRangeMarkedWeightedRawCovarianceExact D hD ρ hρ hρ1 p hp k k t
  have HF:(∫a,F a*F a ∂μ)=(t:ℝ)*‖G‖^2:=by
    simp_rw [←pow_two]
    exact asepFiniteRangeMarkedEnvMartingaleArrowNormEnergy D hD ρ hρ hρ1 p hp hpos V g hg hR t
  have HX:(∫a,R a*F a ∂μ)=(t:ℝ)*(inner ℂ A G).re:=asepFiniteRangeMarkedWeightedMixedArrowEnergy D hD ρ hρ hρ1 p hp hpos k V g hg hR t
  have HAA:(inner ℂ A A).re=‖A‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) A
  rw [HR,HF,HX,norm_add_sq (𝕜:=ℂ),HAA]
  change _=(t:ℝ)*(‖A‖^2+2*(inner ℂ A G).re+‖G‖^2)
  ring


theorem asepFiniteRangeMarkedWeightedCorrectedBracketCoeffMean (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (k:{z:Site // z∈D}→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    (asepFiniteRangeMarkedWeightedCorrectedBracketCoeff D ρ p k V g ∅).re=
      ‖asepFiniteRangeWeightedRawTagArrowField ρ D p k+asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let F:=asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale D ρ p k V g
  let B:=asepFiniteRangeMarkedWeightedCorrectedCylinderBracket D ρ p k V g
  let C:=asepFiniteRangeMarkedWeightedCorrectedBracketObs D ρ p k V g
  have H:= (asepFiniteRangeMarkedWeightedCorrectedCylinderBracketMartingale D hD ρ hρ hρ1 p hp hpos k V g hg hR).2.2 0 1 (by norm_num) univ MeasurableSet.univ
  rw [Measure.restrict_univ] at H
  change (∫a,F 1 a^2-B 1 a ∂μ)=∫a,F 0 a^2-B 0 a ∂μ at H
  have hRaw:∀ᵐa∂μ,∀i:{z:Site // z∈D},asepFiniteRangeMarkedCompensatedCount D p i 0 a=0:=by
    rw [ae_all_iff]
    intro i
    filter_upwards [asepFiniteRangeMarkedCountInitialZeroAE D ρ hρ hρ1 p hp,asepFiniteRangeMarkedAdaptedCumulativeRateExactAllAE D ρ hρ hρ1 p hp i] with a h0 ha
    simp [asepFiniteRangeMarkedCompensatedCount,h0,ha 0,asepFiniteRangeMarkedIntegratedRate]
  have hzero:∀ᵐa∂μ,F 0 a^2-B 0 a=0:=by
    filter_upwards [hRaw,asepFiniteRangeMarkedWeightedCorrectedBracketObsIntegralAE D ρ hρ hρ1 p hp hpos k V g hg hR] with a ha hb
    unfold F B asepFiniteRangeMarkedWeightedCorrectedCylinderMartingale asepFiniteRangeMarkedWeightedRawMartingale
    simp_rw [ha,mul_zero,Finset.sum_const_zero,zero_add]
    rw [hb 0]
    simp [asepFiniteRangeMarkedEnvMartingale,asepFiniteRangeMarkedAdaptedSupIntegral,asepFiniteRangeMarkedSupIntegrated]
  rw [integral_congr_ae hzero,integral_zero] at H
  have hF:=asepFiniteRangeMarkedWeightedCorrectedCylinderL2 D ρ hρ hρ1 p hp hpos k V g 1
  have hF2:Integrable (fun a=>F 1 a^2) μ:=(memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have hB:Integrable (B 1) μ:=by
    apply (asepFiniteRangeMarkedSupIntegratedIntegrable D μ C 0 1).congr
    filter_upwards [asepFiniteRangeMarkedWeightedCorrectedBracketObsIntegralAE D ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
    exact (ha 1).symm
  rw [integral_sub hF2 hB] at H
  have he:(∫a,B 1 a ∂μ)=(∫a,asepFiniteRangeMarkedSupIntegrated D C 0 1 a ∂μ):=by
    apply integral_congr_ae
    filter_upwards [asepFiniteRangeMarkedWeightedCorrectedBracketObsIntegralAE D ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
    exact ha 1
  have hMean:=asepFiniteRangeMarkedEnvCylinderIntegratedMean D hD ρ hρ hρ1 p hp hpos _ _ (asepFiniteRangeMarkedWeightedCorrectedBracketCoeffSupport D ρ p k V g) 0 1
  change (∫a,asepFiniteRangeMarkedSupIntegrated D C 0 1 a ∂μ)=_ at hMean
  simp only [NNReal.coe_one,one_mul] at hMean
  have hVar:=asepFiniteRangeMarkedWeightedCorrectedCylinderSquareMean D hD ρ hρ hρ1 p hp hpos k V g hg hR 1
  change (∫a,F 1 a^2 ∂μ)=_ at hVar
  simp only [NNReal.coe_one,one_mul] at hVar
  exact hMean.symm.trans (he.symm.trans ((sub_eq_zero.mp H).symm.trans hVar))

#print axioms asepFiniteRangeMarkedWeightedRawMartingaleL2
#print axioms asepFiniteRangeMarkedWeightedCorrectedCylinderL2
#print axioms asepFiniteRangeMarkedWeightedCorrectedCylinderSquareMean
#print axioms asepFiniteRangeMarkedWeightedCorrectedBracketCoeffMean
end
end ASEPTwoPin
