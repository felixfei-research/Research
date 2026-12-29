import ASEPActualPalmMarkedPhysicalCylinderResidual
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem actualPalmMarkedResidualIntegratedIdentity (lam ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (a:ActualPalmMarkedRealTimePath) (T:NNReal):
    actualPalmMarkedSupIntegrated (actualPalmMarkedEnvCylinder ρ (actualPalmTaggedCylinderResidualSupport V) (actualPalmTaggedCylinderResidualCoeff lam ρ p k V g)) 0 T a=
      lam*actualPalmMarkedSupIntegrated (actualPalmMarkedEnvCylinder ρ V g) 0 T a-
      actualPalmMarkedSupIntegrated (actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)) 0 T a-
      actualPalmMarkedSupIntegrated (actualPalmMarkedEnvCylinder ρ actualPalmTaggedDriftSupport (actualPalmTaggedDriftCoeff ρ p k)) 0 T a:=by
  let F:=actualPalmMarkedEnvCylinder ρ V g
  let G:=actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)
  let D:=actualPalmMarkedEnvCylinder ρ actualPalmTaggedDriftSupport (actualPalmTaggedDriftCoeff ρ p k)
  have hI (U:actualPalmMarkedSupClosure):IntervalIntegrable (fun v:ℝ=>(U.1 (actualPalmMarkedJointRegularization a (0+v.toNNReal))).re) volume 0 (T:ℝ):=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0≤(T:ℝ) from T.2)]
    exact Integrable.of_bound ((actualPalmMarkedJointSupTimeEvalMeasurable 0 U).comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable ‖U‖
      (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) U.1 _))
  unfold actualPalmMarkedSupIntegrated
  have he:∀v:ℝ,((actualPalmMarkedEnvCylinder ρ (actualPalmTaggedCylinderResidualSupport V) (actualPalmTaggedCylinderResidualCoeff lam ρ p k V g)).1 (actualPalmMarkedJointRegularization a (0+v.toNNReal))).re=
      lam*(F.1 (actualPalmMarkedJointRegularization a (0+v.toNNReal))).re-
      (G.1 (actualPalmMarkedJointRegularization a (0+v.toNNReal))).re-
      (D.1 (actualPalmMarkedJointRegularization a (0+v.toNNReal))).re:=by
    intro v
    unfold F G D
    simp_rw [actualPalmMarkedEnvCylinderEval]
    rw [actualPalmTaggedCylinderResidualEval lam ρ p k V g hg]
    simp [Complex.sub_re,Complex.mul_re]
  simp_rw [he]
  have hS:IntervalIntegrable (fun v:ℝ=>lam*(F.1 (actualPalmMarkedJointRegularization a (0+v.toNNReal))).re-(G.1 (actualPalmMarkedJointRegularization a (0+v.toNNReal))).re) volume 0 (T:ℝ):=(hI F).const_mul lam |>.sub (hI G)
  rw [intervalIntegral.integral_sub hS (hI D),intervalIntegral.integral_sub ((hI F).const_mul lam) (hI G),intervalIntegral.integral_const_mul]

def actualPalmMarkedPhysicalCylinderRemainder (lam ρ:ℝ) (p:Fin 4→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (T:NNReal) (a:ActualPalmMarkedRealTimePath):ℝ:=
  lam*actualPalmMarkedSupIntegrated (actualPalmMarkedEnvCylinder ρ V g) 0 T a+
    ((actualPalmMarkedEnvCylinder ρ V g).1 (actualPalmMarkedJointRegularization a 0)).re-
    ((actualPalmMarkedEnvCylinder ρ V g).1 (actualPalmMarkedJointRegularization a T)).re-
    actualPalmMarkedSupIntegrated (actualPalmMarkedEnvCylinder ρ (actualPalmTaggedCylinderResidualSupport V) (actualPalmTaggedCylinderResidualCoeff lam ρ p k V g)) 0 T a

theorem actualPalmMarkedPhysicalDisplacementCylinderRemainderAE (lam ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀T:NNReal,
      actualPalmMarkedCenteredAxisDisplacement ρ p k T a=
        actualPalmMarkedAxisRawMartingale p k T a+actualPalmMarkedEnvMartingale ρ p V g T a+
        actualPalmMarkedPhysicalCylinderRemainder lam ρ p k V g T a:=by
  filter_upwards [actualPalmMarkedCenteredAxisDisplacementRawDriftAE ρ hρ hρ1 p hp hpos k,
    actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE ρ hρ hρ1 p hp hpos (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)] with a hD hI
  intro T
  rw [hD T]
  unfold actualPalmMarkedEnvMartingale actualPalmMarkedPhysicalCylinderRemainder
  dsimp only
  rw [hI T,actualPalmMarkedResidualIntegratedIdentity lam ρ p k V g hg a T]
  ring

#print axioms actualPalmMarkedResidualIntegratedIdentity
#print axioms actualPalmMarkedPhysicalDisplacementCylinderRemainderAE
end
end ASEPTwoPin
