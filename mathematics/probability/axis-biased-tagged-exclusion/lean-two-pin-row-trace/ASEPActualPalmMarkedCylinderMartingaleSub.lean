import ASEPActualPalmMarkedCylinderGraphSub
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem actualPalmMarkedSupIntegratedSub (F G:actualPalmMarkedSupClosure) (s d:NNReal) (a:ActualPalmMarkedRealTimePath):
    actualPalmMarkedSupIntegrated (F-G) s d a=actualPalmMarkedSupIntegrated F s d a-actualPalmMarkedSupIntegrated G s d a:=by
  have hI (U:actualPalmMarkedSupClosure):IntervalIntegrable (fun v:ℝ=>(U.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re) volume 0 (d:ℝ):=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0≤(d:ℝ) from d.2)]
    exact Integrable.of_bound ((actualPalmMarkedJointSupTimeEvalMeasurable s U).comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable ‖U‖
      (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) U.1 _))
  unfold actualPalmMarkedSupIntegrated
  change (∫v in 0..(d:ℝ),(F.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))-G.1 (actualPalmMarkedJointRegularization a (s+v.toNNReal))).re)=_
  simp_rw [Complex.sub_re]
  exact intervalIntegral.integral_sub (hI F) (hI G)

theorem actualPalmMarkedCylinderUnionSub (ρ:ℝ) (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0):
    actualPalmMarkedEnvCylinder ρ (V∪W) (fun B=>g B-h B)=
      actualPalmMarkedEnvCylinder ρ V g-actualPalmMarkedEnvCylinder ρ W h:=by
  apply Subtype.ext;apply lp.ext
  funext z
  rw [Submodule.coe_sub,lp.coeFn_sub,Pi.sub_apply]
  simp_rw [actualPalmMarkedEnvCylinderEval]
  exact congrFun (actualPalmCylinderUnionSubEval ρ _ V W g h hg hh) z.1

theorem actualPalmMarkedCylinderUnionSubGenerator (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0):
    actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport (V∪W)) (actualPalmCylinderGenerator ρ p (V∪W) (fun B=>g B-h B))=
      actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g)-
      actualPalmMarkedEnvCylinder ρ (actualPalmCylinderSupport W) (actualPalmCylinderGenerator ρ p W h):=by
  apply Subtype.ext;apply lp.ext
  funext z
  rw [Submodule.coe_sub,lp.coeFn_sub,Pi.sub_apply]
  simp_rw [actualPalmMarkedEnvCylinderEval]
  exact congrFun (actualPalmCylinderUnionSubGeneratorEval ρ hρ hρ1 p V W g h hg hh) z.1

theorem actualPalmMarkedEnvMartingaleUnionSubAE (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Fin 4→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i:Fin 4,p i) (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0):
    ∀ᵐa∂actualPalmMarkedRealTimeMeasure ρ hρ hρ1 p hp,∀t:NNReal,
      actualPalmMarkedEnvMartingale ρ p (V∪W) (fun B=>g B-h B) t a=
        actualPalmMarkedEnvMartingale ρ p V g t a-actualPalmMarkedEnvMartingale ρ p W h t a:=by
  filter_upwards [actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE ρ hρ hρ1 p hp hpos (actualPalmCylinderSupport (V∪W)) (actualPalmCylinderGenerator ρ p (V∪W) (fun B=>g B-h B)),
    actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE ρ hρ hρ1 p hp hpos (actualPalmCylinderSupport V) (actualPalmCylinderGenerator ρ p V g),
    actualPalmMarkedAdaptedEnvCylinderIntegralExactAllAE ρ hρ hρ1 p hp hpos (actualPalmCylinderSupport W) (actualPalmCylinderGenerator ρ p W h)] with a H Hv Hw
  intro t
  unfold actualPalmMarkedEnvMartingale
  dsimp only
  rw [H t,Hv t,Hw t,actualPalmMarkedCylinderUnionSub ρ V W g h hg hh,
    actualPalmMarkedCylinderUnionSubGenerator ρ hρ hρ1 p V W g h hg hh,actualPalmMarkedSupIntegratedSub]
  simp only [Submodule.coe_sub,lp.coeFn_sub,Pi.sub_apply,Complex.sub_re]
  ring

#print axioms actualPalmMarkedSupIntegratedSub
#print axioms actualPalmMarkedCylinderUnionSub
#print axioms actualPalmMarkedCylinderUnionSubGenerator
#print axioms actualPalmMarkedEnvMartingaleUnionSubAE
end
end ASEPTwoPin
