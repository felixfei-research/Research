import ASEPActualPalmMarkedCylinderInitialIntegratedError
import ASEPActualPalmMarkedMixedBracketDensity
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedMixedBracketLocalError (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (i:Fin 4) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∃C:ℝ,0≤C∧∀ε:ℝ,0<ε→∃K:ℝ,0≤K∧∀s d:NNReal,0<d→(d:ℝ)≤1→(8*(∑j:Fin 4,p j))*(d:ℝ)≤1/2→
      ∀B:Set ActualPalmMarkedRealTimePath,B∈actualPalmMarkedPastEvents s→
      |(∫a in B,actualPalmMarkedCompensatedIncrement p i s d a*actualPalmMarkedEnvDynkinIncrement ρ p V g s d a
         ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)-
       (∫a in B,actualPalmMarkedSupIntegrated (actualPalmMarkedMixedBracketObs ρ p i V g) s d a ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp)|
        ≤ε*C*(d:ℝ)+K*(d:ℝ)^2:=by
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  let H:=actualPalmMarkedMixedBracketObs ρ p i V g
  let A:= -2*(inner ℂ (actualPalmCylinderLp V g hg) (actualPalmCylinderGeneratorLp ρ p V g hg)).re
  let D:=‖actualPalmCylinderLp V g hg‖*actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) (actualPalmCylinderSupport (actualPalmCylinderSupport V))
    (actualPalmCylinderGenerator ρ p (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g))
  let f:=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g
  let M:=actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) V g
  have hM:∀η,‖f η‖≤M:=actualPalmCylinderUniformBoundEval ρ _ V g
  have hM0:0≤M:=(norm_nonneg _).trans (hM (fun _=>false))
  have hD:0≤D:=mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ _ _ _ (fun _=>false)))
  let V' :=actualPalmMarkedMixedBracketSupport i V
  let g' :=actualPalmMarkedMixedBracketCoeff ρ p i g
  have hg':∀B,¬B⊆V'→g' B=0:=actualPalmMarkedMixedBracketCoeffSupport ρ p i V g hg
  have hR':∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V' g' η).im=0:=by
    intro η
    unfold V' g'
    rw [actualPalmMarkedMixedBracketCoeffEval ρ hρ hρ1 p i V g hg,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,hR,hR]
    ring
  refine ⟨|A|+1,by positivity,fun ε hε=>?_⟩
  obtain ⟨K,hK,HK⟩:=actualPalmMarkedCylinderInitialIntegratedError ρ hρ hρ1 p hp hpos V' g' hg' hR' ε hε
  let C1:ℝ:=(p i*(1-ρ))*‖G‖+ε⁻¹*(p i)^2+p i*‖G‖
  let C2:ℝ:=(2*M)*(actualPalmMarkedTaylorTailConstant V.card+2)*(8*(∑j:Fin 4,p j))^2
  have hC1:0≤C1:=add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hp i) (sub_nonneg.mpr hρ1.le)) (norm_nonneg _)) (mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg _))) (mul_nonneg (hp i) (norm_nonneg _))
  have hC2:0≤C2:=by unfold C2;have h:=actualPalmMarkedTaylorTailConstantNonneg V.card;positivity
  refine ⟨K+ε*D+C1+C2,by positivity,?_⟩
  intro s d hd hd1 hd2 B hB
  let X:=fun a:ActualPalmMarkedRealTimePath=>(F.1 (actualPalmMarkedJointRegularization a (s+d))).re-(F.1 (actualPalmMarkedJointRegularization a s)).re
  let Y:=fun a:ActualPalmMarkedRealTimePath=>(H.1 (actualPalmMarkedJointRegularization a s)).re
  let E:=∫a in B,actualPalmMarkedCompensatedIncrement p i s d a*actualPalmMarkedEnvDynkinIncrement ρ p V g s d a ∂μ
  let R:=∫a in B,actualPalmMarkedRawInc i s d a*X a ∂μ
  let P:=∫a in B,(d:ℝ)*Y a ∂μ
  let Q:=∫a in B,actualPalmMarkedSupIntegrated H s d a ∂μ
  have h1:=actualPalmMarkedMixedCompensatorLocalizedError ρ hρ hρ1 p hp hpos i V g s d B ε hε
  change |E-R|≤ε*(∫a,X a^2 ∂μ)+C1*(d:ℝ)^2 at h1
  have h2:=actualPalmMarkedMixedRawEndpointHistoryFirstJump ρ hρ hρ1 p hp hpos V f (actualPalmCylinderEvalObservableSupport ρ _ V g) M hM i s d hd hd2 B hB
  have hX (a:ActualPalmMarkedRealTimePath):X a=(f (actualPalmMarkedEnvRegularization a (s+d))-f (actualPalmMarkedEnvRegularization a s)).re:=by
    unfold X F f
    simp_rw [actualPalmMarkedEnvCylinderEval,Complex.sub_re]
    rfl
  have hY (a:ActualPalmMarkedRealTimePath):Y a=actualPalmTagGradientReal f p i (actualPalmMarkedEnvRegularization a s):=
    actualPalmMarkedMixedBracketObsEval ρ hρ hρ1 p i V g hg _
  have h2':|R-P|≤C2*(d:ℝ)^2:=by
    unfold R P
    simp_rw [hX,hY]
    exact h2.trans_eq (by unfold C2;ring)
  have h3:|Q-P|≤ε*(d:ℝ)+K*(d:ℝ)^2:=by
    have HE:=HK s d hd1 B
    change |∫a in B,(∫v in 0..(d:ℝ),(H.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re-Y a) ∂μ|≤_ at HE
    have he (a:ActualPalmMarkedRealTimePath):(∫v in 0..(d:ℝ),(H.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re-Y a)=
        actualPalmMarkedSupIntegrated H s d a-(d:ℝ)*Y a:=by
      rw [intervalIntegral.integral_sub,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      · rfl
      · change IntervalIntegrable (fun v:ℝ=>(H.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re) volume 0 (d:ℝ)
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0≤(d:ℝ) from d.2)]
        exact Integrable.of_bound ((actualPalmMarkedJointSupTimeEvalMeasurable s H).comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable ‖H‖
          (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) H.1 _))
      · exact intervalIntegrable_const
    simp_rw [he] at HE
    rw [integral_sub (actualPalmMarkedSupIntegratedIntegrable μ H s d).integrableOn ((actualPalmMarkedRegularizedSupRealIntegrable μ H s).const_mul (d:ℝ)).integrableOn] at HE
    exact HE
  have h4:=actualPalmMarkedEnvCylinderEndpointEnergyError ρ hρ hρ1 p hp hpos V g hg hR s d
  change |(∫a,X a^2 ∂μ)-A*(d:ℝ)|≤D*(d:ℝ)^2 at h4
  have hx:(∫a,X a^2 ∂μ)≤|A| *(d:ℝ)+D*(d:ℝ)^2:=by
    have h6:(∫a,X a^2 ∂μ)-A*(d:ℝ)≤D*(d:ℝ)^2:=(le_abs_self _).trans h4
    have h7:A*(d:ℝ)≤|A| *(d:ℝ):=mul_le_mul_of_nonneg_right (le_abs_self A) d.2
    linarith only [h6,h7]
  change |E-Q|≤_
  calc
    _≤|E-R|+|R-Q|:=abs_sub_le _ _ _
    _≤|E-R|+(|R-P|+|P-Q|):=add_le_add_left (abs_sub_le _ _ _) _
    _≤(ε*(∫a,X a^2 ∂μ)+C1*(d:ℝ)^2)+(C2*(d:ℝ)^2+(ε*(d:ℝ)+K*(d:ℝ)^2)):=add_le_add h1 (add_le_add h2' (by rwa [abs_sub_comm P Q]))
    _≤_:=by nlinarith [mul_le_mul_of_nonneg_left hx hε.le]

#print axioms actualPalmMarkedMixedBracketLocalError
end
end ASEPTwoPin
