import ASEPFiniteRangeMarkedCylinderBracketCoefficient
import ASEPActualPalmMarkedLocalizedEndpointSquareDynkin
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem asepFiniteRangeMarkedLocalizedEndpointSquareDynkin (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i∈D,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (s d:NNReal) (B:Set (ASEPFiniteRangeMarkedRealTimePath D)) (hB:@MeasurableSet _ ((asepFiniteRangeMarkedNaturalPast D) s) B):
    let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
    let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
    let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
    let J:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V)
      (asepFiniteRangeCylinderGenerator ρ D p V (actualCylinderSquaredCoefficient ρ (Real.sqrt (ρ*(1-ρ))) V g))
    (∫a in B,((F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re-(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re)^2 ∂μ)=
    (∫a in B,asepFiniteRangeMarkedSupIntegrated D J s d a-2*(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re*asepFiniteRangeMarkedSupIntegrated D G s d a ∂μ):=by
  dsimp only
  let μ:=asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=asepFiniteRangeMarkedRealTimeProbability D ρ hρ hρ1 p hp
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  let χ:=Real.sqrt (ρ*(1-ρ))
  let g2:=actualCylinderSquaredCoefficient ρ χ V g
  let F2:=asepFiniteRangeMarkedEnvCylinder D ρ V g2
  let J:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g2)
  let X:=fun a=>(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re
  let Y:=fun a=>(F.1 (asepFiniteRangeMarkedJointRegularization D a s)).re
  let I:=asepFiniteRangeMarkedSupIntegrated D G s d
  let K:=asepFiniteRangeMarkedSupIntegrated D J s d
  have hX:=asepFiniteRangeMarkedCylinderEndpointL2 D μ F (s+d)
  have hY:=asepFiniteRangeMarkedCylinderEndpointL2 D μ F s
  have hI:=asepFiniteRangeMarkedSupIntegratedL2 D μ G s d
  have hK:=asepFiniteRangeMarkedSupIntegratedIntegrable D μ J s d
  have hF2 (a:(ASEPFiniteRangeMarkedRealTimePath D)) (t:NNReal):
      (F2.1 (asepFiniteRangeMarkedJointRegularization D a t)).re=((F.1 (asepFiniteRangeMarkedJointRegularization D a t)).re)^2:=by
    unfold F2 F g2
    simp_rw [asepFiniteRangeMarkedEnvCylinderEval]
    rw [actualCylinderSquaredEval ρ χ (Real.sqrt_pos.2 (mul_pos hρ (by linarith))) (Real.sq_sqrt (mul_nonneg hρ.le (by linarith))),Complex.ofReal_re]
    rw [Complex.sq_norm,Complex.normSq_apply,hR]
    ring
  have hD2:=asepFiniteRangeMarkedNaturalPastEnvDynkin D ρ hρ hρ1 p hp hpos V g2 (actualCylinderSquaredSupport ρ χ V g) s d B hB
  change (∫a in B,(F2.1 (asepFiniteRangeMarkedJointRegularization D a (s+d))).re-(F2.1 (asepFiniteRangeMarkedJointRegularization D a s)).re-K a ∂μ)=0 at hD2
  simp_rw [hF2] at hD2
  change (∫a in B,X a^2-Y a^2-K a ∂μ)=0 at hD2
  have hD:=asepFiniteRangeMarkedNaturalPastEnvDynkin D ρ hρ hρ1 p hp hpos V g hg s d
  have hYpast:@StronglyMeasurable _ _ _ ((asepFiniteRangeMarkedNaturalPast D) s) Y:=(Complex.continuous_re.measurable.comp ((asepFiniteRangeMarkedSupObservableMeasurable D F).comp (asepFiniteRangeMarkedNaturalPastEvaluation D s s le_rfl))).stronglyMeasurable
  have hYD:=actualPalmBoundedPastMultiplierLocalizedZero ((asepFiniteRangeMarkedNaturalPastLE D) s) μ
    (asepFiniteRangeMarkedEnvDynkinIncrement D ρ p V g s d)
    (asepFiniteRangeMarkedEnvDynkinIncrementIntegrable D μ ρ p V g s d) hD Y hYpast ‖F‖ (norm_nonneg _)
      (Eventually.of_forall fun a=>(Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) F.1 _)) B hB
  change (∫a in B,Y a*(X a-Y a-I a) ∂μ)=0 at hYD
  have hA:Integrable (fun a=>(X a-Y a)^2) μ:=(memLp_two_iff_integrable_sq (hX.sub hY).aestronglyMeasurable).mp (hX.sub hY)
  have hS:Integrable (fun a=>X a^2-Y a^2-K a) μ:=(((memLp_two_iff_integrable_sq hX.aestronglyMeasurable).mp hX).sub ((memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mp hY)).sub hK
  have hP:Integrable (fun a=>Y a*(X a-Y a-I a)) μ:=hY.integrable_mul ((hX.sub hY).sub hI)
  have hQ:Integrable (fun a=>K a-2*Y a*I a) μ:=by
    simpa only [mul_assoc] using hK.sub ((hY.integrable_mul hI).const_mul 2)
  change (∫a in B,(X a-Y a)^2 ∂μ)=(∫a in B,K a-2*Y a*I a ∂μ)
  calc
    _=∫a in B,(X a^2-Y a^2-K a)-2*(Y a*(X a-Y a-I a))+(K a-2*Y a*I a) ∂μ:=integral_congr_ae (Eventually.of_forall fun a=>by ring)
    _=_:=by
      have hsum:Integrable (fun a=>X a^2-Y a^2-K a-2*(Y a*(X a-Y a-I a))) (μ.restrict B):=hS.integrableOn.sub ((hP.const_mul 2).integrableOn)
      rw [integral_add hsum hQ.integrableOn,integral_sub hS.integrableOn ((hP.const_mul 2).integrableOn),integral_const_mul,hD2,hYD,mul_zero,sub_zero,zero_add]

#print axioms asepFiniteRangeMarkedLocalizedEndpointSquareDynkin
end
end ASEPTwoPin
