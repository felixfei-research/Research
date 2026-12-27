import ChasmanOrthogonalGroup

namespace ChasmanFreePlate
noncomputable section
open Set Filter MeasureTheory MeasureTheory.Measure Matrix Metric
open scoped Topology BigOperators ENNReal
set_option maxHeartbeats 2000000

def plateOrthoEquiv {d:ℕ}(R:PlateOG d):(Fin d→ℝ)≃L[ℝ](Fin d→ℝ):=
  (LinearEquiv.ofLinear ((R:Matrix (Fin d) (Fin d) ℝ).mulVecLin)
    ((R:Matrix (Fin d) (Fin d) ℝ)ᵀ.mulVecLin)
    (by
      apply LinearMap.ext
      intro x
      funext i
      change ((R:Matrix (Fin d) (Fin d) ℝ)*ᵥ((R:Matrix (Fin d) (Fin d) ℝ)ᵀ*ᵥx)) i=x i
      rw [Matrix.mulVec_mulVec,plate_ortho_mul_transpose,Matrix.one_mulVec])
    (by
      apply LinearMap.ext
      intro x
      funext i
      change ((R:Matrix (Fin d) (Fin d) ℝ)ᵀ*ᵥ((R:Matrix (Fin d) (Fin d) ℝ)*ᵥx)) i=x i
      rw [Matrix.mulVec_mulVec,plate_ortho_transpose_mul,Matrix.one_mulVec])).toContinuousLinearEquiv

lemma plate_ortho_apply {d:ℕ}(R:PlateOG d)(x:Fin d→ℝ):
    plateOrthoEquiv R x=(R:Matrix (Fin d) (Fin d) ℝ)*ᵥx:=rfl

lemma plate_ortho_symm_apply {d:ℕ}(R:PlateOG d)(x:Fin d→ℝ):
    (plateOrthoEquiv R).symm x=plateOrthoEquiv (R⁻¹) x:=by
  change (R:Matrix (Fin d) (Fin d) ℝ)ᵀ*ᵥx=((R⁻¹:PlateOG d):Matrix (Fin d) (Fin d) ℝ)*ᵥx
  rw [plate_ortho_inv_matrix]

lemma plate_ortho_apply_mul {d:ℕ}(R S:PlateOG d)(x:Fin d→ℝ):
    plateOrthoEquiv (R*S) x=plateOrthoEquiv R (plateOrthoEquiv S x):=by
  simp only [plate_ortho_apply,Submonoid.coe_mul,Matrix.mulVec_mulVec]

theorem plate_ortho_dot_product {d:ℕ}(R:PlateOG d)(x y:Fin d→ℝ):
    (plateOrthoEquiv R x) ⬝ᵥ (plateOrthoEquiv R y)=x⬝ᵥy:=by
  simp only [plate_ortho_apply]
  rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,Matrix.mulVec_mulVec,plate_ortho_transpose_mul,Matrix.one_mulVec]

theorem plate_ortho_radius {d:ℕ}(R:PlateOG d)(x:Fin d→ℝ):
    actualRadius (plateOrthoEquiv R x)=actualRadius x:=by
  apply (sq_eq_sq₀ (actual_radius_nonneg _) (actual_radius_nonneg _)).mp
  rw [actual_radius_sq,actual_radius_sq]
  simpa only [dotProduct,pow_two] using plate_ortho_dot_product R x x

lemma plate_ortho_ball_preimage {d:ℕ}(R:PlateOG d):
    (plateOrthoEquiv R) ⁻¹' actualOriginBall d=actualOriginBall d:=by
  rw [actual_originBall_eq_radiusBall]
  ext x
  change actualRadius (plateOrthoEquiv R x)<1 ↔ actualRadius x<1
  rw [plate_ortho_radius]

def plateClosedBallK (d:ℕ):TopologicalSpace.PositiveCompacts (Fin d→ℝ):=by
  let S:Set (Fin d→ℝ):={x|actualRadius x≤1}
  have hS:IsClosed S:=isClosed_le actual_radius_continuous continuous_const
  have hB:Bornology.IsBounded S:=Metric.isBounded_closedBall.subset (t:=closedBall (0:Fin d→ℝ) 1)
    (fun x hx=>by rw [mem_closedBall,dist_zero_right]; exact (actual_radius_dominates_norm x).trans hx)
  have HC:=hB.isCompact_closure
  rw [hS.closure_eq] at HC
  refine ⟨⟨S,HC⟩,?_⟩
  have hSub:actualRadiusBall d 1⊆S:=fun x hx=>show actualRadius x≤1 from (show actualRadius x<1 from hx).le
  have H:=interior_mono hSub
  rw [(actual_radiusBall_isOpen d 1).interior_eq] at H
  exact ⟨0,H (by simp [actualRadiusBall,actual_radius_zero])⟩

theorem plate_ortho_map_volume {d:ℕ}(R:PlateOG d):
    Measure.map (plateOrthoEquiv R) volume=(volume:Measure (Fin d→ℝ)):=by
  let e:=plateOrthoEquiv R
  let ν:=Measure.map e volume
  let K:=plateClosedBallK d
  letI:ν.IsAddHaarMeasure:=e.isAddHaarMeasure_map volume
  have H1:=Measure.addHaarMeasure_unique ν K
  have H2:=Measure.addHaarMeasure_unique (volume:Measure (Fin d→ℝ)) K
  have HK:ν (↑K:Set (Fin d→ℝ))=(volume:Measure (Fin d→ℝ)) (↑K:Set (Fin d→ℝ)):=by
    change Measure.map e volume (↑K)=_
    rw [Measure.map_apply e.continuous.measurable K.isCompact.measurableSet]
    congr 1
    ext x
    change actualRadius (e x)≤1 ↔ actualRadius x≤1
    rw [plate_ortho_radius]
  change ν=volume
  rw [H1,HK,←H2]

theorem plate_ortho_map_ball {d:ℕ}(R:PlateOG d):
    MeasurePreserving (plateOrthoEquiv R) (volume.restrict (actualOriginBall d))
      (volume.restrict (actualOriginBall d)):=by
  refine ⟨(plateOrthoEquiv R).continuous.measurable,?_⟩
  nth_rewrite 1 [←plate_ortho_ball_preimage R]
  rw [←Measure.restrict_map (plateOrthoEquiv R).continuous.measurable
    (actual_originBall_measurable d),plate_ortho_map_volume]

#print axioms plate_ortho_dot_product
#print axioms plate_ortho_map_volume
#print axioms plate_ortho_map_ball
end
end ChasmanFreePlate
