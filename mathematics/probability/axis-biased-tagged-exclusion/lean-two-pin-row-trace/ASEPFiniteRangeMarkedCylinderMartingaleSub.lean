import ASEPFiniteRangeMarkedCylinderGraphSub
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 2000000

theorem asepFiniteRangeMarkedSupIntegratedSub (D:Finset Site) (F G:(asepFiniteRangeMarkedSupClosure D)) (s d:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):
    asepFiniteRangeMarkedSupIntegrated D (F-G) s d a=asepFiniteRangeMarkedSupIntegrated D F s d a-asepFiniteRangeMarkedSupIntegrated D G s d a:=by
  have hI (U:(asepFiniteRangeMarkedSupClosure D)):IntervalIntegrable (fun v:ℝ=>(U.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re) volume 0 (d:ℝ):=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0≤(d:ℝ) from d.2)]
    exact Integrable.of_bound ((asepFiniteRangeMarkedJointSupTimeEvalMeasurable D s U).comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable ‖U‖
      (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) U.1 _))
  unfold asepFiniteRangeMarkedSupIntegrated
  change (∫v in 0..(d:ℝ),(F.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))-G.1 (asepFiniteRangeMarkedJointRegularization D a (s+v.toNNReal))).re)=_
  simp_rw [Complex.sub_re]
  exact intervalIntegral.integral_sub (hI F) (hI G)

theorem asepFiniteRangeMarkedCylinderUnionSub (D:Finset Site) (ρ:ℝ) (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0):
    asepFiniteRangeMarkedEnvCylinder D ρ (V∪W) (fun B=>g B-h B)=
      asepFiniteRangeMarkedEnvCylinder D ρ V g-asepFiniteRangeMarkedEnvCylinder D ρ W h:=by
  apply Subtype.ext;apply lp.ext
  funext z
  rw [Submodule.coe_sub,lp.coeFn_sub,Pi.sub_apply]
  simp_rw [asepFiniteRangeMarkedEnvCylinderEval]
  exact congrFun (actualPalmCylinderUnionSubEval ρ _ V W g h hg hh) z.1

theorem asepFiniteRangeMarkedCylinderUnionSubGenerator (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ)
    (V W:Finset Site) (g h:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0):
    asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D (V∪W)) (asepFiniteRangeCylinderGenerator ρ D p (V∪W) (fun B=>g B-h B))=
      asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)-
      asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D W) (asepFiniteRangeCylinderGenerator ρ D p W h):=by
  apply Subtype.ext;apply lp.ext
  funext z
  rw [Submodule.coe_sub,lp.coeFn_sub,Pi.sub_apply]
  simp_rw [asepFiniteRangeMarkedEnvCylinderEval]
  exact congrFun (asepFiniteRangeCylinderUnionSubGeneratorEval D ρ hρ hρ1 p V W g h hg hh) z.1

theorem asepFiniteRangeMarkedEnvMartingaleUnionSubAE (D:Finset Site) (ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (V W:Finset Site) (g h:Finset Site→ℂ)
    (hg:∀B,¬B⊆V→g B=0) (hh:∀B,¬B⊆W→h B=0):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀t:NNReal,
      asepFiniteRangeMarkedEnvMartingale D ρ p (V∪W) (fun B=>g B-h B) t a=
        asepFiniteRangeMarkedEnvMartingale D ρ p V g t a-asepFiniteRangeMarkedEnvMartingale D ρ p W h t a:=by
  filter_upwards [asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D (V∪W)) (asepFiniteRangeCylinderGenerator ρ D p (V∪W) (fun B=>g B-h B)),
    asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g),
    asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D W) (asepFiniteRangeCylinderGenerator ρ D p W h)] with a H Hv Hw
  intro t
  unfold asepFiniteRangeMarkedEnvMartingale
  dsimp only
  rw [H t,Hv t,Hw t,asepFiniteRangeMarkedCylinderUnionSub D ρ V W g h hg hh,
    asepFiniteRangeMarkedCylinderUnionSubGenerator D ρ hρ hρ1 p V W g h hg hh,asepFiniteRangeMarkedSupIntegratedSub]
  simp only [Submodule.coe_sub,lp.coeFn_sub,Pi.sub_apply,Complex.sub_re]
  ring

#print axioms asepFiniteRangeMarkedSupIntegratedSub
#print axioms asepFiniteRangeMarkedCylinderUnionSub
#print axioms asepFiniteRangeMarkedCylinderUnionSubGenerator
#print axioms asepFiniteRangeMarkedEnvMartingaleUnionSubAE
end
end ASEPTwoPin
