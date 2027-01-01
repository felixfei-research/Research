import RobinCapsuleIntervalChart
import RobinSurfaceIntrinsic
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal Interval
namespace RobinFull
set_option maxHeartbeats 2100000
theorem cap_interval_surface_measure (a:ℝ) (ha:0<a):
    surfaceMeasure (capIntervalBody a ha)=Measure.dirac (capIntervalCoord.symm (-a))+Measure.dirac (capIntervalCoord.symm a) := by
  let K:=capIntervalBody a ha
  let μ:=Measure.dirac (capIntervalCoord.symm (-a))+Measure.dirac (capIntervalCoord.symm a)
  let T:=capIntervalCoord.toContinuousLinearEquiv.toContinuousLinearMap
  let N:=fun z:Point 1=>if z=capIntervalCoord.symm a then T else -T
  have hN:Measurable N:=measurable_const.ite (measurableSet_singleton _) measurable_const
  have hT:‖T‖=1:=capIntervalCoord.toLinearIsometry.norm_toContinuousLinearMap
  have hNorm:∀ z,‖N z‖=1:=by intro z;unfold N;split_ifs <;> simp [hT]
  change radialSurface K.region K.center=μ
  apply radial_surface_intrinsic_unique K.region K.inside (by decide) μ N hN (ae_of_all _ hNorm)
  intro φ hφ hφc v
  have hF:ContDiff ℝ 1 (fun t:ℝ=>φ (capIntervalCoord.symm t)):=((hφ.of_le (by simp))).comp capIntervalCoord.symm.toContinuousLinearEquiv.contDiff
  have hE (z:Point 1):lineDeriv ℝ φ z v=capIntervalCoord v*bulkPartial 0 φ z:=by
    rw [(hφ.differentiable (by simp) z).lineDeriv_eq_fderiv]
    have H:v=capIntervalCoord v•EuclideanSpace.single 0 (1:ℝ):=by ext i;have hi:i=0:=Subsingleton.elim _ _;subst i;simp [capIntervalCoord,PiLp.smul_apply]
    conv_lhs => rw [H]
    unfold bulkPartial
    rw [map_smul,smul_eq_mul]
  simp_rw [hE]
  rw [cap_interval_bulk a ha,integral_const_mul]
  simp_rw [←cap_interval_deriv φ (hφ.of_le (by simp))]
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (show -a≤a by linarith)]
  rw [intervalIntegral.integral_deriv_eq_sub (fun t _=>hF.differentiable (by simp) t) ((hF.continuous_deriv (by simp)).intervalIntegrable _ _)]
  unfold μ
  have hI (z:Point 1):Integrable (fun x=>φ x*N x v) (Measure.dirac z):=integrable_dirac (by exact enorm_lt_top)
  rw [integral_add_measure (hI _) (hI _),integral_dirac _ _,integral_dirac _ _]
  have hne:capIntervalCoord.symm (-a)≠capIntervalCoord.symm a:=fun h=>by linarith [capIntervalCoord.symm.injective h]
  dsimp only [N]
  rw [if_neg hne,if_pos rfl]
  change capIntervalCoord v*(φ (capIntervalCoord.symm a)-φ (capIntervalCoord.symm (-a)))=φ (capIntervalCoord.symm (-a))*(-capIntervalCoord v)+φ (capIntervalCoord.symm a)*capIntervalCoord v
  ring
theorem cap_interval_surface_integral (a:ℝ) (ha:0<a) {F:Point 1→ℝ} (hF:Continuous F):
    (∫ z,F z ∂surfaceMeasure (capIntervalBody a ha))=F (capIntervalCoord.symm (-a))+F (capIntervalCoord.symm a) := by
  rw [cap_interval_surface_measure a ha,integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac _ _,integral_dirac _ _]
#print axioms cap_interval_surface_measure
#print axioms cap_interval_surface_integral
end RobinFull
