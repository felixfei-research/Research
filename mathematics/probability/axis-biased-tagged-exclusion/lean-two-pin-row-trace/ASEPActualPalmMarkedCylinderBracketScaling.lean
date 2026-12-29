import ASEPActualPalmMarkedCylinderCenteredCoefficient
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedCenteredCylinderTimeIntegral (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (a:ActualPalmMarkedRealTimePath) (T:ℝ) (hT:0≤T):
    actualPalmMarkedEnvTimeIntegral (actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V (actualPalmCylinderCenteredCoeff g)) a T=
      actualPalmMarkedSupIntegrated (actualPalmMarkedEnvCylinder ρ V g) 0 T.toNNReal a-T*(g ∅).re:=by
  unfold actualPalmMarkedEnvTimeIntegral actualPalmMarkedEnvRealObs actualPalmMarkedSupIntegrated
  rw [Real.coe_toNNReal _ hT]
  simp only [zero_add]
  have he (v:ℝ):((actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V (actualPalmCylinderCenteredCoeff g)).1 (actualPalmMarkedEnvRegularization a v.toNNReal)).re=
      ((actualPalmMarkedEnvCylinder ρ V g).1 (actualPalmMarkedJointRegularization a v.toNNReal)).re-(g ∅).re:=by
    rw [actualPalmSupCylinderClosedVectorEval,actualPalmMarkedEnvCylinderEval,actualPalmCylinderCenteredCoeffEval,Complex.sub_re]
    rfl
  simp_rw [he]
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  · let G:=actualPalmMarkedEnvCylinder ρ V g
    change IntervalIntegrable (fun v:ℝ=>(G.1 (actualPalmMarkedJointRegularization a v.toNNReal)).re) volume 0 T
    have hm:Measurable (fun v:ℝ=>(G.1 (actualPalmMarkedJointRegularization a v.toNNReal)).re):=by
      simpa only [zero_add] using (actualPalmMarkedJointSupTimeEvalMeasurable 0 G).comp (measurable_const.prodMk measurable_id)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) G.1 _))
  · exact intervalIntegrable_const

theorem actualPalmMarkedCylinderBracketScalingL2 (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    Tendsto (fun T:ℝ=>∫a,(T⁻¹*actualPalmMarkedCylinderBracket ρ p V g T.toNNReal a-
      ‖actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2)^2
      ∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  let U:=actualPalmMarkedCylinderBracketSupport V
  let b:=actualPalmMarkedCylinderBracketCoeff ρ p V g
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) U (actualPalmCylinderCenteredCoeff b)
  have hb:∀B,¬B⊆U→b B=0:=actualPalmMarkedCylinderBracketCoeffSupport ρ p V g
  have hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) U b η).im=0:=by
    intro η
    unfold U b
    rw [actualPalmMarkedCylinderBracketCoeffEval ρ hρ hρ1 p V g hg hR,Complex.ofReal_im]
  have hIm: (b ∅).im=0:=actualPalmCylinderRealMeanImaginaryZero ρ hρ hρ1 U b hb hReal
  have hF:∀η,(F.1 η).im=0:=by
    intro η
    unfold F
    rw [actualPalmSupCylinderClosedVectorEval,actualPalmCylinderCenteredCoeffEval,Complex.sub_im,hReal,hIm,sub_zero]
  have hC:=actualPalmCylinderCenteredCoefficientZero ρ hρ hρ1 U b hb
  have H:=actualPalmMarkedCenteredEnvTimeAverageL2 ρ hρ hρ1 p hp hpos F hF hC
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [actualPalmMarkedCylinderBracketExactAE ρ hρ hρ1 p hp hpos V g] with a ha
  have hE:=actualPalmMarkedCenteredCylinderTimeIntegral ρ U b a T hT.le
  change actualPalmMarkedEnvTimeIntegral F a T=actualPalmMarkedSupIntegrated (actualPalmMarkedCylinderBracketObs ρ p V g) 0 T.toNNReal a-T*(b ∅).re at hE
  rw [hE,ha T.toNNReal]
  have hm:(b ∅).re=‖actualPalmArrowGradientCLM ρ hρ hρ1 p hp hpos (actualPalmMarkedCylinderGraphVector ρ p V g hg)‖^2:=actualPalmMarkedCylinderBracketCoeffMean ρ hρ hρ1 p hp hpos V g hg hR
  rw [←hm]
  let C:ℝ:=(b ∅).re
  let I:ℝ:=actualPalmMarkedSupIntegrated (actualPalmMarkedCylinderBracketObs ρ p V g) 0 T.toNNReal a
  change T⁻¹^2*(I-T*C)^2=(T⁻¹*I-C)^2
  field_simp
  <;> ring

#print axioms actualPalmMarkedCenteredCylinderTimeIntegral
#print axioms actualPalmMarkedCylinderBracketScalingL2
end
end ASEPTwoPin
