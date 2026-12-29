import ASEPActualPalmMarkedPastLocalizedMultiplier
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

theorem actualPalmMarkedLocalizedEndpointSquareDynkin (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (hp:∀i,0≤p i) (hpos:0<∑i:Fin 4,p i) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0)
    (s d:NNReal) (B:Set ActualPalmMarkedRealTimePath) (hB:@MeasurableSet _ (actualPalmMarkedNaturalPast s) B):
    let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
    let F:=actualPalmMarkedEnvCylinder ρ V g
    let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
    let J:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V)
      (actualPalmCylinderGenerator ρ p V (actualCylinderSquaredCoefficient ρ (Real.sqrt (ρ*(1-ρ))) V g))
    (∫a in B,((F.1 (actualPalmMarkedJointRegularization a (s+d))).re-(F.1 (actualPalmMarkedJointRegularization a s)).re)^2 ∂μ)=
    (∫a in B,actualPalmMarkedSupIntegrated J s d a-2*(F.1 (actualPalmMarkedJointRegularization a s)).re*actualPalmMarkedSupIntegrated G s d a ∂μ):=by
  dsimp only
  let μ:=actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp
  haveI:IsProbabilityMeasure μ:=actualPalmMarkedRealTimeProbability ρ hρ hρ1 p hp
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  let χ:=Real.sqrt (ρ*(1-ρ))
  let g2:=actualCylinderSquaredCoefficient ρ χ V g
  let F2:=actualPalmMarkedEnvCylinder ρ V g2
  let J:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g2)
  let X:=fun a=>(F.1 (actualPalmMarkedJointRegularization a (s+d))).re
  let Y:=fun a=>(F.1 (actualPalmMarkedJointRegularization a s)).re
  let I:=actualPalmMarkedSupIntegrated G s d
  let K:=actualPalmMarkedSupIntegrated J s d
  have hX:=actualPalmMarkedCylinderEndpointL2 μ F (s+d)
  have hY:=actualPalmMarkedCylinderEndpointL2 μ F s
  have hI:=actualPalmMarkedSupIntegratedL2 μ G s d
  have hK:=actualPalmMarkedSupIntegratedIntegrable μ J s d
  have hF2 (a:ActualPalmMarkedRealTimePath) (t:NNReal):
      (F2.1 (actualPalmMarkedJointRegularization a t)).re=((F.1 (actualPalmMarkedJointRegularization a t)).re)^2:=by
    unfold F2 F g2
    simp_rw [actualPalmMarkedEnvCylinderEval]
    rw [actualCylinderSquaredEval ρ χ (Real.sqrt_pos.2 (mul_pos hρ (by linarith))) (Real.sq_sqrt (mul_nonneg hρ.le (by linarith))),Complex.ofReal_re]
    rw [Complex.sq_norm,Complex.normSq_apply,hR]
    ring
  have hD2:=actualPalmMarkedNaturalPastEnvDynkin ρ hρ hρ1 p hp hpos V g2 (actualCylinderSquaredSupport ρ χ V g) s d B hB
  change (∫a in B,(F2.1 (actualPalmMarkedJointRegularization a (s+d))).re-(F2.1 (actualPalmMarkedJointRegularization a s)).re-K a ∂μ)=0 at hD2
  simp_rw [hF2] at hD2
  change (∫a in B,X a^2-Y a^2-K a ∂μ)=0 at hD2
  have hD:=actualPalmMarkedNaturalPastEnvDynkin ρ hρ hρ1 p hp hpos V g hg s d
  have hYpast:@StronglyMeasurable _ _ _ (actualPalmMarkedNaturalPast s) Y:=(Complex.continuous_re.measurable.comp ((actualPalmMarkedSupObservableMeasurable F).comp (actualPalmMarkedNaturalPastEvaluation s s le_rfl))).stronglyMeasurable
  have hYD:=actualPalmBoundedPastMultiplierLocalizedZero (actualPalmMarkedNaturalPastLE s) μ
    (actualPalmMarkedEnvDynkinIncrement ρ p V g s d)
    (actualPalmMarkedEnvDynkinIncrementIntegrable μ ρ p V g s d) hD Y hYpast ‖F‖ (norm_nonneg _)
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

#print axioms actualPalmMarkedLocalizedEndpointSquareDynkin
end
end ASEPTwoPin
