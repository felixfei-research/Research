import RobinCapsuleNormalizedForms
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
set_option maxHeartbeats 1700000
def capIntervalCoord:Point 1≃ₗᵢ[ℝ]ℝ where
  toFun z:=z 0
  invFun x:=EuclideanSpace.single 0 x
  left_inv z:=by ext i;have hi:i=0:=Subsingleton.elim _ _;subst i;simp
  right_inv x:=by simp
  map_add' z w:=rfl
  map_smul' a z:=rfl
  norm_map' z:=by
    change ‖z 0‖=‖z‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_one]
def capIntervalBody (a:ℝ) (ha:0<a):CenteredRegion 1:=⟨ballRegion 0 a ha,0,mem_ball_self ha⟩
theorem cap_interval_preimage (a:ℝ) (ha:0<a):
    capIntervalCoord.symm ⁻¹' (capIntervalBody a ha).region.carrier=Ioo (-a) a := by
  ext x
  change capIntervalCoord.symm x∈ball 0 a ↔ x∈Ioo (-a) a
  rw [mem_ball,dist_zero_right,LinearIsometryEquiv.norm_map,Real.norm_eq_abs,abs_lt]
  rfl
theorem cap_interval_bulk (a:ℝ) (ha:0<a) (F:Point 1→ℝ):
    (∫ z in (capIntervalBody a ha).region.carrier,F z)=∫ x in Ioo (-a) a,F (capIntervalCoord.symm x) := by
  have H:=capIntervalCoord.symm.measurePreserving
  have E:=capIntervalCoord.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding.setIntegral_map (μ:=(volume:Measure ℝ)) F (capIntervalBody a ha).region.carrier
  rw [show (capIntervalCoord.symm.toHomeomorph.toMeasurableEquiv:ℝ→Point 1)=capIntervalCoord.symm from rfl,H.map_eq,cap_interval_preimage a ha] at E
  exact E
theorem cap_interval_deriv (f:Point 1→ℝ) (hf:ContDiff ℝ 1 f) (x:ℝ):
    deriv (fun t=>f (capIntervalCoord.symm t)) x=bulkPartial 0 f (capIntervalCoord.symm x) := by
  have H:= (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x capIntervalCoord.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasDerivAt
  exact H.deriv
theorem cap_interval_lift_deriv {g:ℝ→ℝ} (hg:ContDiff ℝ 1 g) (x:Point 1):
    bulkPartial 0 (g∘capIntervalCoord) x=deriv g (capIntervalCoord x) := by
  have H:=((hg.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x capIntervalCoord.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).fderiv
  unfold bulkPartial
  change (fderiv ℝ (g ∘ ⇑capIntervalCoord.toContinuousLinearEquiv.toContinuousLinearMap) x) _=_
  rw [H]
  change deriv g (capIntervalCoord x) * capIntervalCoord (EuclideanSpace.single 0 1)=_
  simp [capIntervalCoord]
#print axioms cap_interval_preimage
#print axioms cap_interval_bulk
#print axioms cap_interval_deriv
#print axioms cap_interval_lift_deriv
end RobinFull
