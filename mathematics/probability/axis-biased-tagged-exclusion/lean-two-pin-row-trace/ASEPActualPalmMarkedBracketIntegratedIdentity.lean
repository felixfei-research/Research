import ASEPActualPalmMarkedLocalizedEndpointSquareDynkin
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 5000000

def actualPalmMarkedCylinderBracketObs (ρ:ℝ) (p:Fin 4→ℝ) (V:Finset Site) (g:Finset Site→ℂ):actualPalmMarkedSupClosure:=
  actualPalmMarkedEnvCylinder ρ (actualPalmMarkedCylinderBracketSupport V) (actualPalmMarkedCylinderBracketCoeff ρ p V g)

theorem actualPalmMarkedCylinderBracketObsEval (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (z:ActualPalmMarkedState):
    ((actualPalmMarkedCylinderBracketObs ρ p V g).1 z).re=actualPalmMarkedCylinderBracketDensity ρ p V g z.1:=by
  unfold actualPalmMarkedCylinderBracketObs
  rw [actualPalmMarkedEnvCylinderEval,actualPalmMarkedCylinderBracketCoeffEval ρ hρ hρ1 p V g hg hR,Complex.ofReal_re]

theorem actualPalmMarkedCylinderBracketIntegratedIdentity (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (hR:∀η,(actualCylinderEval ρ (Real.sqrt (ρ*(1-ρ))) V g η).im=0) (s d:NNReal) (a:ActualPalmMarkedRealTimePath):
    let F:=actualPalmMarkedEnvCylinder ρ V g
    let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
    let J:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V)
      (actualPalmCylinderGenerator ρ p V (actualCylinderSquaredCoefficient ρ (Real.sqrt (ρ*(1-ρ))) V g))
    let H:=actualPalmMarkedCylinderBracketObs ρ p V g
    actualPalmMarkedSupIntegrated J s d a-2*(F.1 (actualPalmMarkedJointRegularization a s)).re*actualPalmMarkedSupIntegrated G s d a-
    actualPalmMarkedSupIntegrated H s d a=
      ∫v in 0..(d:ℝ),2*((F.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re-
        (F.1 (actualPalmMarkedJointRegularization a s)).re)*(G.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re:=by
  dsimp only
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  let J:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V (actualCylinderSquaredCoefficient ρ (Real.sqrt (ρ*(1-ρ))) V g))
  let H:=actualPalmMarkedCylinderBracketObs ρ p V g
  let E:=fun (Q:actualPalmMarkedSupClosure) (v:ℝ)=>(Q.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re
  let Y:ℝ:=(F.1 (actualPalmMarkedJointRegularization a s)).re
  have hI (Q:actualPalmMarkedSupClosure):IntervalIntegrable (E Q) volume 0 (d:ℝ):=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0≤(d:ℝ) from d.2)]
    exact Integrable.of_bound ((actualPalmMarkedJointSupTimeEvalMeasurable s Q).comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable ‖Q‖
      (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) Q.1 _))
  change (∫v in 0..(d:ℝ),E J v)-2*Y*(∫v in 0..(d:ℝ),E G v)-(∫v in 0..(d:ℝ),E H v)=_
  rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub (hI J) ((hI G).const_mul (2*Y)),
    ←intervalIntegral.integral_sub ((hI J).sub ((hI G).const_mul (2*Y))) (hI H)]
  apply intervalIntegral.integral_congr
  intro v hv
  have hE:E H v=E J v-2*E F v*E G v:=by
    unfold E H J F G
    rw [actualPalmMarkedCylinderBracketObsEval ρ hρ hρ1 p V g hg hR,actualPalmMarkedCylinderBracketDensityGenerator ρ hρ hρ1 p V g hg hR]
    simp_rw [actualPalmMarkedEnvCylinderEval]
  change E J v-2*Y*E G v-E H v=2*(E F v-Y)*E G v
  rw [hE]
  ring

#print axioms actualPalmMarkedCylinderBracketObsEval
#print axioms actualPalmMarkedCylinderBracketIntegratedIdentity
end
end ASEPTwoPin
