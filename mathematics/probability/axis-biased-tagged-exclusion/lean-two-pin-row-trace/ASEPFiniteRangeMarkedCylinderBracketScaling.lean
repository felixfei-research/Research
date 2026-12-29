import ASEPFiniteRangeMarkedCylinderBracketMean
import ASEPActualPalmMarkedCylinderBracketScaling
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedCenteredCylinderTimeIntegral (D:Finset Site) (ρ:ℝ) (V:Finset Site) (g:Finset Site→ℂ)
    (a:(ASEPFiniteRangeMarkedRealTimePath D)) (T:ℝ) (hT:0≤T):
    asepFiniteRangeMarkedEnvTimeIntegral D (actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V (actualPalmCylinderCenteredCoeff g)) a T=
      asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedEnvCylinder D ρ V g) 0 T.toNNReal a-T*(g ∅).re:=by
  unfold asepFiniteRangeMarkedEnvTimeIntegral asepFiniteRangeMarkedEnvRealObs asepFiniteRangeMarkedSupIntegrated
  rw [Real.coe_toNNReal _ hT]
  simp only [zero_add]
  have he (v:ℝ):((actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) V (actualPalmCylinderCenteredCoeff g)).1 (asepFiniteRangeMarkedEnvRegularization D a v.toNNReal)).re=
      ((asepFiniteRangeMarkedEnvCylinder D ρ V g).1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re-(g ∅).re:=by
    rw [actualPalmSupCylinderClosedVectorEval,asepFiniteRangeMarkedEnvCylinderEval,actualPalmCylinderCenteredCoeffEval,Complex.sub_re]
    rfl
  simp_rw [he]
  rw [intervalIntegral.integral_sub,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  · let G:=asepFiniteRangeMarkedEnvCylinder D ρ V g
    change IntervalIntegrable (fun v:ℝ=>(G.1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re) volume 0 T
    have hm:Measurable (fun v:ℝ=>(G.1 (asepFiniteRangeMarkedJointRegularization D a v.toNNReal)).re):=by
      simpa only [zero_add] using (asepFiniteRangeMarkedJointSupTimeEvalMeasurable D 0 G).comp (measurable_const.prodMk measurable_id)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
    exact Integrable.of_bound hm.stronglyMeasurable.aestronglyMeasurable ‖G‖
      (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) G.1 _))
  · exact intervalIntegrable_const

theorem asepFiniteRangeMarkedCylinderBracketScalingL2 (D:Finset Site) (hD:∀z∈D,z≠0) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0):
    Tendsto (fun T:ℝ=>∫a,(T⁻¹*asepFiniteRangeMarkedCylinderBracket D ρ p V g T.toNNReal a-
      ‖asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2)^2
      ∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp) atTop (𝓝 0):=by
  let U:=asepFiniteRangeMarkedCylinderBracketSupport D V
  let b:=asepFiniteRangeMarkedCylinderBracketCoeff D ρ p V g
  let F:=actualPalmSupCylinderClosedVector ρ (Real.sqrt (ρ*(1-ρ))) U (actualPalmCylinderCenteredCoeff b)
  have hb:∀B,¬B⊆U→b B=0:=asepFiniteRangeMarkedCylinderBracketCoeffSupport D ρ p V g
  have hReal:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) U b η).im=0:=by
    intro η
    unfold U b
    rw [asepFiniteRangeMarkedCylinderBracketCoeffEval D ρ hρ hρ1 p V g hg hR,Complex.ofReal_im]
  have hIm: (b ∅).im=0:=actualPalmCylinderRealMeanImaginaryZero ρ hρ hρ1 U b hb hReal
  have hF:∀η,(F.1 η).im=0:=by
    intro η
    unfold F
    rw [actualPalmSupCylinderClosedVectorEval,actualPalmCylinderCenteredCoeffEval,Complex.sub_im,hReal,hIm,sub_zero]
  have hC:=actualPalmCylinderCenteredCoefficientZero ρ hρ hρ1 U b hb
  have H:=asepFiniteRangeMarkedCenteredEnvTimeAverageL2 ρ hρ hρ1 D hD p hp hpos F hF hC
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [asepFiniteRangeMarkedCylinderBracketExactAE D ρ hρ hρ1 p hp hpos V g] with a ha
  have hE:=asepFiniteRangeMarkedCenteredCylinderTimeIntegral D ρ U b a T hT.le
  change asepFiniteRangeMarkedEnvTimeIntegral D F a T=asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedCylinderBracketObs D ρ p V g) 0 T.toNNReal a-T*(b ∅).re at hE
  rw [hE,ha T.toNNReal]
  have hm:(b ∅).re=‖asepFiniteRangeArrowGradientCLM ρ hρ hρ1 D hD p hp hpos (asepFiniteRangeMarkedCylinderGraphVector D ρ p V g hg)‖^2:=asepFiniteRangeMarkedCylinderBracketCoeffMean D hD ρ hρ hρ1 p hp hpos V g hg hR
  rw [←hm]
  let C:ℝ:=(b ∅).re
  let I:ℝ:=asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedCylinderBracketObs D ρ p V g) 0 T.toNNReal a
  change T⁻¹^2*(I-T*C)^2=(T⁻¹*I-C)^2
  field_simp
  <;> ring

#print axioms asepFiniteRangeMarkedCenteredCylinderTimeIntegral
#print axioms asepFiniteRangeMarkedCylinderBracketScalingL2
end
end ASEPTwoPin
