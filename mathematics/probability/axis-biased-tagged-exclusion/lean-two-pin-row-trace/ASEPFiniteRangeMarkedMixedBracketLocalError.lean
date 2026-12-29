import ASEPFiniteRangeMarkedCylinderInitialIntegratedError
import ASEPFiniteRangeMarkedMixedBracketDensity
import ASEPActualPalmMarkedMixedBracketLocalError
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedMixedBracketLocalError (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (i:{z:Site // z∈D}) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    ∃C:ℝ,0≤C∧∀ε:ℝ,0<ε→∃K:ℝ,0≤K∧∀s d:NNReal,0<d→(d:ℝ)≤1→(16*(∑j∈D,p j))*(d:ℝ)≤1/2→
      ∀B:Set (ASEPFiniteRangeMarkedRealTimePath D),B∈asepFiniteRangeMarkedPastEvents D s→
      |(∫a in B,asepFiniteRangeMarkedCompensatedIncrement D p i s d a*asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a
         ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)-
       (∫a in B,asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedMixedBracketObs D ρ p i V g) s d a ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp)|
        ≤ε*C*(d:ℝ)+K*(d:ℝ)^2:=by
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  let H:=asepFiniteRangeMarkedMixedBracketObs D ρ p i V g
  let A:= -2*(inner ℂ (actualPalmCylinderLp V g hg) (asepFiniteRangeCylinderGeneratorLp ρ D p V g hg)).re
  let Q0:=‖actualPalmCylinderLp V g hg‖*actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) (asepFiniteRangeCylinderSupport D (asepFiniteRangeCylinderSupport D V))
    (asepFiniteRangeCylinderGenerator ρ D p (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g))
  let f:=actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g
  let M:=actualPalmCylinderUniformBound ρ (Real.sqrt (ρ*(1-ρ))) V g
  have hM:∀η,‖f η‖≤M:=actualPalmCylinderUniformBoundEval ρ _ V g
  have hM0:0≤M:=(norm_nonneg _).trans (hM (fun _=>false))
  have hDen:0≤Q0:=mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (actualPalmCylinderUniformBoundEval ρ _ _ _ (fun _=>false)))
  let V' :=asepFiniteRangeMarkedMixedBracketSupport D i V
  let g' :=asepFiniteRangeMarkedMixedBracketCoeff D ρ p i g
  have hg':∀B,¬B⊆V'→g' B=0:=asepFiniteRangeMarkedMixedBracketCoeffSupport D ρ p i V g hg
  have hR':∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V' g' η).im=0:=by
    intro η
    unfold V' g'
    rw [asepFiniteRangeMarkedMixedBracketCoeffEval D ρ hρ hρ1 p i V g hg,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_im,hR,hR]
    ring
  refine ⟨|A|+1,by positivity,fun ε hε=>?_⟩
  obtain ⟨K,hK,HK⟩:=asepFiniteRangeMarkedCylinderInitialIntegratedError D hD ρ hρ hρ1 p hp hpos V' g' hg' hR' ε hε
  let C1:ℝ:=(p i*(1-ρ))*‖G‖+ε⁻¹*(p i)^2+p i*‖G‖
  let C2:ℝ:=(2*M)*(actualPalmMarkedTaylorTailConstant V.card+2)*(16*(∑j∈D,p j))^2
  have hC1:0≤C1:=add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (hp i) (sub_nonneg.mpr hρ1.le)) (norm_nonneg _)) (mul_nonneg (inv_nonneg.mpr hε.le) (sq_nonneg _))) (mul_nonneg (hp i) (norm_nonneg _))
  have hC2:0≤C2:=by unfold C2;have h:=actualPalmMarkedTaylorTailConstantNonneg V.card;positivity
  refine ⟨K+ε*Q0+C1+C2,by positivity,?_⟩
  intro s d hd hd1 hd2 B hB
  let X:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re
  let Y:=fun a:(ASEPFiniteRangeMarkedRealTimePath D)=>(H.1 (asepFiniteRangeMarkedJointRegularization D a s)).re
  let E:=∫a in B,asepFiniteRangeMarkedCompensatedIncrement D p i s d a*asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d a ∂μ
  let R:=∫a in B,asepFiniteRangeMarkedRawInc D i s d a*X a ∂μ
  let P:=∫a in B,(d:ℝ)*Y a ∂μ
  let Q:=∫a in B,asepFiniteRangeMarkedSupIntegrated D H s d a ∂μ
  have h1:=asepFiniteRangeMarkedMixedCompensatorLocalizedError D hD ρ hρ hρ1 p hp hpos i V g s d B ε hε
  change |E-R|≤ε*(∫a,X a^2 ∂μ)+C1*(d:ℝ)^2 at h1
  have h2:=asepFiniteRangeMarkedMixedRawEndpointHistoryFirstJump D ρ hρ hρ1 p hp hD hpos V f (actualPalmCylinderEvalObservableSupport ρ _ V g) M hM i s d hd hd2 B hB
  have hX (a:(ASEPFiniteRangeMarkedRealTimePath D)):X a=(f (asepFiniteRangeMarkedEnvRegularization D a (s+d))-f (asepFiniteRangeMarkedEnvRegularization D a s)).re:=by
    unfold X F f
    simp_rw [asepFiniteRangeMarkedEnvCylinderEval,Complex.sub_re]
    rfl
  have hY (a:(ASEPFiniteRangeMarkedRealTimePath D)):Y a=asepFiniteRangeTagGradientReal D f p i (asepFiniteRangeMarkedEnvRegularization D a s):=
    asepFiniteRangeMarkedMixedBracketObsEval D ρ hρ hρ1 p i V g hg _
  have h2':|R-P|≤C2*(d:ℝ)^2:=by
    unfold R P
    simp_rw [hX,hY]
    exact h2.trans_eq (by unfold C2;ring)
  have h3:|Q-P|≤ε*(d:ℝ)+K*(d:ℝ)^2:=by
    have HE:=HK s d hd1 B
    change |∫a in B,(∫v in 0..(d:ℝ),(H.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re-Y a) ∂μ|≤_ at HE
    have he (a:(ASEPFiniteRangeMarkedRealTimePath D)):(∫v in 0..(d:ℝ),(H.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re-Y a)=
        asepFiniteRangeMarkedSupIntegrated D H s d a-(d:ℝ)*Y a:=by
      rw [intervalIntegral.integral_sub,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      · rfl
      · change IntervalIntegrable (fun v:ℝ=>(H.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re) volume 0 (d:ℝ)
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0≤(d:ℝ) from d.2)]
        exact Integrable.of_bound ((asepFiniteRangeMarkedJointSupTimeEvalMeasurable D s H).comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable ‖H‖
          (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) H.1 _))
      · exact intervalIntegrable_const
    simp_rw [he] at HE
    rw [integral_sub (asepFiniteRangeMarkedSupIntegratedIntegrable D μ H s d).integrableOn ((asepFiniteRangeMarkedRegularizedSupRealIntegrable D μ H s).const_mul (d:ℝ)).integrableOn] at HE
    exact HE
  have h4:=asepFiniteRangeMarkedEnvCylinderEndpointEnergyError D hD ρ hρ hρ1 p hp hpos V g hg hR s d
  change |(∫a,X a^2 ∂μ)-A*(d:ℝ)|≤Q0*(d:ℝ)^2 at h4
  have hx:(∫a,X a^2 ∂μ)≤|A| *(d:ℝ)+Q0*(d:ℝ)^2:=by
    have h6:(∫a,X a^2 ∂μ)-A*(d:ℝ)≤Q0*(d:ℝ)^2:=(le_abs_self _).trans h4
    have h7:A*(d:ℝ)≤|A| *(d:ℝ):=mul_le_mul_of_nonneg_right (le_abs_self A) d.2
    linarith only [h6,h7]
  change |E-Q|≤_
  calc
    _≤|E-R|+|R-Q|:=abs_sub_le _ _ _
    _≤|E-R|+(|R-P|+|P-Q|):=add_le_add_left (abs_sub_le _ _ _) _
    _≤(ε*(∫a,X a^2 ∂μ)+C1*(d:ℝ)^2)+(C2*(d:ℝ)^2+(ε*(d:ℝ)+K*(d:ℝ)^2)):=add_le_add h1 (add_le_add h2' (by rwa [abs_sub_comm P Q]))
    _≤_:=by nlinarith [mul_le_mul_of_nonneg_left hx hε.le]

#print axioms asepFiniteRangeMarkedMixedBracketLocalError
end
end ASEPTwoPin
