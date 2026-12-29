import ASEPFiniteRangeMarkedPhysicalCylinderResidual
import ASEPActualPalmMarkedPhysicalDisplacementRemainder
open Classical Finset BigOperators ENNReal MeasureTheory Set Filter Topology ProbabilityTheory
namespace ASEPTwoPin
noncomputable section
set_option maxHeartbeats 4000000

theorem asepFiniteRangeMarkedResidualIntegratedIdentity (D:Finset Site) (lam ρ:ℝ) (p:Site→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0)
    (a:(ASEPFiniteRangeMarkedRealTimePath D)) (T:NNReal):
    asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeTaggedCylinderResidualSupport D V) (asepFiniteRangeTaggedCylinderResidualCoeff D lam ρ p k V g)) 0 T a=
      lam*asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedEnvCylinder D ρ V g) 0 T a-
      asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)) 0 T a-
      asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedEnvCylinder D ρ (D.image squeezeSite) (asepFiniteRangeDriftCloud ρ D p k)) 0 T a:=by
  let F:=asepFiniteRangeMarkedEnvCylinder D ρ V g
  let G:=asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)
  let R0:=asepFiniteRangeMarkedEnvCylinder D ρ (D.image squeezeSite) (asepFiniteRangeDriftCloud ρ D p k)
  have hI (U:(asepFiniteRangeMarkedSupClosure D)):IntervalIntegrable (fun v:ℝ=>(U.1 (asepFiniteRangeMarkedJointRegularization D a (0+v.toNNReal))).re) volume 0 (T:ℝ):=by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show 0≤(T:ℝ) from T.2)]
    exact Integrable.of_bound ((asepFiniteRangeMarkedJointSupTimeEvalMeasurable D 0 U).comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable ‖U‖
      (Eventually.of_forall fun v=>by rw [Real.norm_eq_abs];exact (Complex.abs_re_le_norm _).trans (lp.norm_apply_le_norm (by simp) U.1 _))
  unfold asepFiniteRangeMarkedSupIntegrated
  have he:∀v:ℝ,((asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeTaggedCylinderResidualSupport D V) (asepFiniteRangeTaggedCylinderResidualCoeff D lam ρ p k V g)).1 (asepFiniteRangeMarkedJointRegularization D a (0+v.toNNReal))).re=
      lam*(F.1 (asepFiniteRangeMarkedJointRegularization D a (0+v.toNNReal))).re-
      (G.1 (asepFiniteRangeMarkedJointRegularization D a (0+v.toNNReal))).re-
      (R0.1 (asepFiniteRangeMarkedJointRegularization D a (0+v.toNNReal))).re:=by
    intro v
    unfold F G R0
    simp_rw [asepFiniteRangeMarkedEnvCylinderEval]
    rw [asepFiniteRangeTaggedCylinderResidualEval D lam ρ p k V g hg]
    simp [Complex.sub_re,Complex.mul_re]
  simp_rw [he]
  have hS:IntervalIntegrable (fun v:ℝ=>lam*(F.1 (asepFiniteRangeMarkedJointRegularization D a (0+v.toNNReal))).re-(G.1 (asepFiniteRangeMarkedJointRegularization D a (0+v.toNNReal))).re) volume 0 (T:ℝ):=(hI F).const_mul lam |>.sub (hI G)
  rw [intervalIntegral.integral_sub hS (hI R0),intervalIntegral.integral_sub ((hI F).const_mul lam) (hI G),intervalIntegral.integral_const_mul]

def asepFiniteRangeMarkedPhysicalCylinderRemainder (D:Finset Site) (lam ρ:ℝ) (p:Site→ℝ) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ)
    (T:NNReal) (a:(ASEPFiniteRangeMarkedRealTimePath D)):ℝ:=
  lam*asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedEnvCylinder D ρ V g) 0 T a+
    ((asepFiniteRangeMarkedEnvCylinder D ρ V g).1 (asepFiniteRangeMarkedJointRegularization D a 0)).re-
    ((asepFiniteRangeMarkedEnvCylinder D ρ V g).1 (asepFiniteRangeMarkedJointRegularization D a T)).re-
    asepFiniteRangeMarkedSupIntegrated D (asepFiniteRangeMarkedEnvCylinder D ρ (asepFiniteRangeTaggedCylinderResidualSupport D V) (asepFiniteRangeTaggedCylinderResidualCoeff D lam ρ p k V g)) 0 T a

theorem asepFiniteRangeMarkedPhysicalDisplacementCylinderRemainderAE (D:Finset Site) (lam ρ:ℝ) (hρ:0<ρ) (hρ1:ρ<1) (p:Site→ℝ) (hp:∀i,0≤p i)
    (hpos:0<∑i∈D,p i) (k:Fin 2) (V:Finset Site) (g:Finset Site→ℂ) (hg:∀B,¬B⊆V→g B=0):
    ∀ᵐa∂asepFiniteRangeMarkedRealTimeMeasure D ρ hρ hρ1 p hp,∀T:NNReal,
      asepFiniteRangeMarkedCenteredAxisDisplacement D ρ p k T a=
        asepFiniteRangeMarkedAxisRawMartingale D p k T a+asepFiniteRangeMarkedEnvMartingale D ρ p V g T a+
        asepFiniteRangeMarkedPhysicalCylinderRemainder D lam ρ p k V g T a:=by
  filter_upwards [asepFiniteRangeMarkedCenteredAxisDisplacementRawDriftAE D ρ hρ hρ1 p hp hpos k,
    asepFiniteRangeMarkedAdaptedEnvCylinderIntegralExactAllAE D ρ hρ hρ1 p hp hpos (asepFiniteRangeCylinderSupport D V) (asepFiniteRangeCylinderGenerator ρ D p V g)] with a hD hI
  intro T
  rw [hD T]
  unfold asepFiniteRangeMarkedEnvMartingale asepFiniteRangeMarkedPhysicalCylinderRemainder
  dsimp only
  rw [hI T,asepFiniteRangeMarkedResidualIntegratedIdentity D lam ρ p k V g hg a T]
  ring

#print axioms asepFiniteRangeMarkedResidualIntegratedIdentity
#print axioms asepFiniteRangeMarkedPhysicalDisplacementCylinderRemainderAE
end
end ASEPTwoPin
