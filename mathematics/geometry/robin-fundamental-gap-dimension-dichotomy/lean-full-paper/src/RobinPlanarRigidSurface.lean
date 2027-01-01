import RobinPlanarRigidRegion
import RobinSurfaceIntrinsic
noncomputable section
open Set Filter MeasureTheory Metric ContinuousLinearMap
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem robin_rigid_contDiff (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2) :
    ContDiff ℝ ∞ (robinRigidHomeo U b) := by
  simpa only [robin_rigid_apply] using U.toContinuousLinearEquiv.contDiff.add contDiff_const
theorem robin_rigid_lineDeriv (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2)
    {φ : Point 2→ℝ} (hφ : ContDiff ℝ ∞ φ) (x v : Point 2) :
    lineDeriv ℝ (φ ∘ robinRigidHomeo U b) x (U.symm v)=lineDeriv ℝ φ (robinRigidHomeo U b x) v := by
  let T:=robinRigidHomeo U b
  let L:=U.toContinuousLinearEquiv.toContinuousLinearMap
  have hC : ContDiff ℝ ∞ (φ ∘ T):=hφ.comp (robin_rigid_contDiff U b)
  have hT : HasFDerivAt T L x := by
    exact L.hasFDerivAt.add_const b
  rw [(hC.differentiable (by simp) x).lineDeriv_eq_fderiv,
    (hφ.differentiable (by simp) (T x)).lineDeriv_eq_fderiv]
  have H:=((hφ.differentiable (by simp) (T x)).hasFDerivAt.comp x hT).fderiv
  rw [H,comp_apply]
  change fderiv ℝ φ (T x) (U (U.symm v))=_
  rw [LinearIsometryEquiv.apply_symm_apply]
theorem robin_rigid_surface (K : CenteredRegion 2) (U : Point 2≃ₗᵢ[ℝ]Point 2) (b : Point 2) :
    MeasurePreserving (robinRigidHomeo U b) (surfaceMeasure (rigidCentered K U b)) (surfaceMeasure K) := by
  let J:=rigidCentered K U b
  let T:=robinRigidHomeo U b
  let L:=U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let σ:=surfaceMeasure J
  let μ:=Measure.map T σ
  let N:=fun y=>(outwardCovector J.region J.center (T.symm y)).comp L
  have hT : Measurable T:=T.continuous.measurable
  letI : IsFiniteMeasure μ := MeasureTheory.Measure.isFiniteMeasure_map σ T
  have hm : Measurable N := ((ContinuousLinearMap.compL ℝ (Point 2) (Point 2) ℝ).flip L).continuous.measurable.comp
    ((outward_covector_measurable J.region J.center).comp T.symm.continuous.measurable)
  have hn : ∀ᵐ y ∂μ,‖N y‖=1 := by
    rw [ae_map_iff hT.aemeasurable (measurableSet_eq_fun hm.norm measurable_const)]
    filter_upwards [surface_covector_norm_one J.region J.inside] with x hx
    dsimp [N]
    rw [Homeomorph.symm_apply_apply]
    change ‖(outwardCovector J.region J.center x).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap‖=1
    rw [steklov_linear_iso_gradient_norm]
    exact hx
  have hGreen : ∀ φ : Point 2→ℝ,ContDiff ℝ ∞ φ→HasCompactSupport φ→
      ∀ v : Point 2,(∫ x in K.region.carrier,lineDeriv ℝ φ x v)=∫ x,φ x*N x v ∂μ := by
    intro φ hφ hC v
    have hG : Measurable (fun y=>φ y*N y v) := hφ.continuous.measurable.mul
      (((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable).comp hm)
    rw [integral_map hT.aemeasurable hG.aestronglyMeasurable]
    have he (x : Point 2) : φ (T x)*N (T x) v=(φ∘T) x*outwardCovector J.region J.center x (U.symm v) := by
      dsimp [N,L]
      rw [Homeomorph.symm_apply_apply]
    simp_rw [he]
    have hφ' : ContDiff ℝ ∞ (φ∘T) := hφ.comp (robin_rigid_contDiff U b)
    have hC' : HasCompactSupport (φ∘T) := hC.comp_homeomorph T
    rw [←smooth_surface_gauss_green J.region J.inside (by norm_num) (U.symm v) hφ' hC']
    have hDer : (fun x=>lineDeriv ℝ (φ∘T) x (U.symm v))=fun x=>lineDeriv ℝ φ (T x) v :=
      funext fun x=>robin_rigid_lineDeriv U b hφ x v
    rw [hDer]
    exact ((robin_rigid_bulk K.region U b).integral_comp T.measurableEmbedding (fun x=>lineDeriv ℝ φ x v)).symm
  refine ⟨hT,?_⟩
  exact (radial_surface_intrinsic_unique K.region K.inside (by norm_num) μ N hm hn hGreen).symm
#print axioms robin_rigid_contDiff
#print axioms robin_rigid_lineDeriv
#print axioms robin_rigid_surface
end RobinFull
