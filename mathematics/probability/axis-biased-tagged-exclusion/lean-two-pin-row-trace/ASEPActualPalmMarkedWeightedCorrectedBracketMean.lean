import ASEPActualPalmMarkedWeightedCorrectedBracketObs
import ASEPActualPalmMarkedWeightedRawCovariance
import ASEPActualPalmMarkedWeightedMixedArrowEnergy
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedWeightedRawMartingaleL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 4→ℝ) (T:NNReal):
    MemLp (actualPalmMarkedWeightedRawMartingale p k T) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
  let f:=fun i:Fin 4=>fun a:ActualPalmMarkedRealTimePath=>k i*actualPalmMarkedCompensatedCount p i T a
  have hI:∀i,MemLp (f i) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=fun i=>(actualPalmMarkedCompensatedCountL2 ρ hρ hρ1 p hp hpos i T).const_mul _
  have hS:∀S:Finset (Fin 4),MemLp (fun a=>∑i∈S,f i a) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=by
    intro S
    induction S using Finset.induction_on with
    | empty=>simp
    | insert i S hi ih=>simp_rw [Finset.sum_insert hi];exact (hI i).add ih
  exact hS Finset.univ

theorem actualPalmMarkedWeightedCorrectedCylinderL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ) (t:NNReal):
    MemLp (actualPalmMarkedWeightedCorrectedCylinderMartingale ρ p k V g t) 2 (actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp):=
  (actualPalmMarkedWeightedRawMartingaleL2 ρ hρ hρ1 p hp hpos k t).add (actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g t)

theorem actualPalmMarkedWeightedCorrectedCylinderSquareMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (t:NNReal):
    (∫a,(actualPalmMarkedWeightedCorrectedCylinderMartingale ρ p k V g t a)^2 ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)=
      (t:ℝ)*‖actualPalmWeightedRawTagArrowField ρ p k+actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  let R:=actualPalmMarkedWeightedRawMartingale p k t
  let F:=actualPalmMarkedEnvMartingale ρ p V g t
  let A:=actualPalmWeightedRawTagArrowField ρ p k
  let G:=actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)
  have hR2:=actualPalmMarkedWeightedRawMartingaleL2 ρ hρ hρ1 p hp hpos k t
  have hF2:=actualPalmMarkedEnvMartingaleL2 ρ hρ hρ1 p hp hpos V g t
  have hRR:Integrable (fun a=>R a*R a) μ:=hR2.integrable_mul hR2
  have hFF:Integrable (fun a=>F a*F a) μ:=hF2.integrable_mul hF2
  have hRF:Integrable (fun a=>R a*F a) μ:=hR2.integrable_mul hF2
  change (∫a,(R a+F a)^2 ∂μ)=(t:ℝ)*‖A+G‖^2
  simp_rw [show ∀a,(R a+F a)^2=(R a*R a+2*(R a*F a))+F a*F a by intro a;ring]
  have hRF2:Integrable (fun a=>2*(R a*F a)) μ:=hRF.const_mul 2
  have hRR2:Integrable (fun a=>R a*R a+2*(R a*F a)) μ:=hRR.add hRF2
  rw [integral_add hRR2 hFF,integral_add hRR hRF2,integral_const_mul]
  have HR: (∫a,R a*R a ∂μ)=(t:ℝ)*(inner ℂ A A).re:=actualPalmMarkedWeightedRawCovarianceExact ρ hρ hρ1 p hp hpos k k t
  have HF:(∫a,F a*F a ∂μ)=(t:ℝ)*‖G‖^2:=by
    simp_rw [←pow_two]
    exact actualPalmMarkedEnvMartingaleArrowNormEnergy ρ hρ hρ1 p hp hpos V g hg hR t
  have HX:(∫a,R a*F a ∂μ)=(t:ℝ)*(inner ℂ A G).re:=actualPalmMarkedWeightedMixedArrowEnergy ρ hρ hρ1 p hp hpos k V g hg hR t
  have HAA:(inner ℂ A A).re=‖A‖^2:=inner_self_eq_norm_sq (𝕜:=ℂ) A
  rw [HR,HF,HX,norm_add_sq (𝕜:=ℂ),HAA]
  change _=(t:ℝ)*(‖A‖^2+2*(inner ℂ A G).re+‖G‖^2)
  ring


theorem actualPalmMarkedWeightedCorrectedBracketCoeffMean (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (k:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    (actualPalmMarkedWeightedCorrectedBracketCoeff ρ p k V g ∅).re=
      ‖actualPalmWeightedRawTagArrowField ρ p k+actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let F:=actualPalmMarkedWeightedCorrectedCylinderMartingale ρ p k V g
  let B:=actualPalmMarkedWeightedCorrectedCylinderBracket ρ p k V g
  let C:=actualPalmMarkedWeightedCorrectedBracketObs ρ p k V g
  have H:= (actualPalmMarkedWeightedCorrectedCylinderBracketMartingale ρ hρ hρ1 p hp hpos k V g hg hR).2.2 0 1 (by norm_num) univ MeasurableSet.univ
  rw [Measure.restrict_univ] at H
  change (∫a,F 1 a^2-B 1 a ∂μ)=∫a,F 0 a^2-B 0 a ∂μ at H
  have hRaw:∀ᵐa∂μ,∀i:Fin 4,actualPalmMarkedCompensatedCount p i 0 a=0:=by rw [ae_all_iff];exact fun i=>actualPalmMarkedRawMartingaleInitialZeroAE ρ hρ hρ1 p hp hpos i
  have hzero:∀ᵐa∂μ,F 0 a^2-B 0 a=0:=by
    filter_upwards [hRaw,actualPalmMarkedWeightedCorrectedBracketObsIntegralAE ρ hρ hρ1 p hp hpos k V g hg hR] with a ha hb
    unfold F B actualPalmMarkedWeightedCorrectedCylinderMartingale actualPalmMarkedWeightedRawMartingale
    simp_rw [ha,mul_zero,Finset.sum_const_zero,zero_add]
    rw [hb 0]
    simp [actualPalmMarkedEnvMartingale,actualPalmMarkedAdaptedSupIntegral,actualPalmMarkedSupIntegrated]
  rw [integral_congr_ae hzero,integral_zero] at H
  have hF:=actualPalmMarkedWeightedCorrectedCylinderL2 ρ hρ hρ1 p hp hpos k V g 1
  have hF2:Integrable (fun a=>F 1 a^2) μ:=(memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have hB:Integrable (B 1) μ:=by
    apply (actualPalmMarkedSupIntegratedIntegrable μ C 0 1).congr
    filter_upwards [actualPalmMarkedWeightedCorrectedBracketObsIntegralAE ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
    exact (ha 1).symm
  rw [integral_sub hF2 hB] at H
  have he:(∫a,B 1 a ∂μ)=(∫a,actualPalmMarkedSupIntegrated C 0 1 a ∂μ):=by
    apply integral_congr_ae
    filter_upwards [actualPalmMarkedWeightedCorrectedBracketObsIntegralAE ρ hρ hρ1 p hp hpos k V g hg hR] with a ha
    exact ha 1
  have hMean:=actualPalmMarkedEnvCylinderIntegratedMean ρ hρ hρ1 p hp hpos _ _ (actualPalmMarkedWeightedCorrectedBracketCoeffSupport ρ p k V g) 0 1
  change (∫a,actualPalmMarkedSupIntegrated C 0 1 a ∂μ)=_ at hMean
  simp only [NNReal.coe_one,one_mul] at hMean
  have hVar:=actualPalmMarkedWeightedCorrectedCylinderSquareMean ρ hρ hρ1 p hp hpos k V g hg hR 1
  change (∫a,F 1 a^2 ∂μ)=_ at hVar
  simp only [NNReal.coe_one,one_mul] at hVar
  exact hMean.symm.trans (he.symm.trans ((sub_eq_zero.mp H).symm.trans hVar))

#print axioms actualPalmMarkedWeightedRawMartingaleL2
#print axioms actualPalmMarkedWeightedCorrectedCylinderL2
#print axioms actualPalmMarkedWeightedCorrectedCylinderSquareMean
#print axioms actualPalmMarkedWeightedCorrectedBracketCoeffMean
end
end ASEPTwoPin
