import RobinCapsuleAxialSlices
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal ENNReal
namespace RobinFull
open RobinCapsule
set_option maxHeartbeats 2000000
def capCrossPull (d:ℕ) (ε:ℝ) (p:ℝ×CrossSection d):Ambient d:=(splitCoordinates d).symm (p.1,ε•p.2)
def capNormalizedRegion (d:ℕ) (D ε:ℝ):Set (ℝ×CrossSection d):=
  {p|p.2∈ball 0 1 ∧ p.1∈Ioo (-(D/2-ε+ε*halfHeight p.2)) (D/2-ε+ε*halfHeight p.2)}
theorem cap_cross_pull_mem (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (p:ℝ×CrossSection d):
    capCrossPull d ε p∈actualCapsule d D ε ↔ p∈capNormalizedRegion d D ε := by
  unfold capCrossPull capNormalizedRegion
  rw [cap_axial_slice_mem d hε hD,capAxialEnd,cap_physical_height_scale d hε]
  simp [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hε,mul_lt_iff_lt_one_right hε]
def capCrossPullEquiv (d:ℕ) (ε:ℝ) (hε:ε≠0):MeasurableEquiv (ℝ×CrossSection d) (Ambient d):=
  ((MeasurableEquiv.refl ℝ).prodCongr ((LinearEquiv.smulOfNeZero ℝ (CrossSection d) ε hε).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv)).trans (splitCoordinates d).symm
theorem cap_cross_pull_map (d:ℕ) {ε:ℝ} (hε:0<ε):
    Measure.map (capCrossPull d ε) (volume:Measure (ℝ×CrossSection d))=ENNReal.ofReal (ε^(d+1))⁻¹ • (volume:Measure (Ambient d)) := by
  let b:=fun y:CrossSection d=>ε•y
  have hb:Measure.map b volume=ENNReal.ofReal (ε^(d+1))⁻¹ • (volume:Measure (CrossSection d)):=by
    simpa [b,finrank_euclideanSpace,abs_of_pos (inv_pos.mpr (pow_pos hε _))] using (Measure.map_addHaar_smul (volume:Measure (CrossSection d)) hε.ne')
  unfold capCrossPull
  change Measure.map ((splitCoordinates d).symm ∘ Prod.map id b) ((volume:Measure ℝ).prod volume)=_
  have hmb:Measurable b:=(continuous_const.smul continuous_id).measurable
  rw [←Measure.map_map (splitCoordinates d).symm.measurable (measurable_id.prodMap hmb)]
  rw [←Measure.map_prod_map volume volume measurable_id hmb,Measure.map_id,hb,Measure.prod_smul_right,Measure.map_smul]
  exact congrArg (fun μ=>ENNReal.ofReal (ε^(d+1))⁻¹ • μ) ((splitCoordinates_preserves d).symm (splitCoordinates d)).map_eq
theorem cap_normalized_bulk_integral (d:ℕ) {D ε:ℝ} (hε:0<ε) (hD:ε<D/2) (f:Ambient d→ℝ):
    (∫ z in actualCapsule d D ε,f z)=ε^(d+1)*(∫ p in capNormalizedRegion d D ε,f (capCrossPull d ε p) ∂(volume:Measure (ℝ×CrossSection d))) := by
  let e:=capCrossPullEquiv d ε hε.ne'
  have he:(e:ℝ×CrossSection d→Ambient d)=capCrossPull d ε:=rfl
  have H:=e.measurableEmbedding.setIntegral_map (μ:=(volume:Measure (ℝ×CrossSection d))) f (actualCapsule d D ε)
  rw [he,cap_cross_pull_map d hε,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hε.le _))] at H
  have hPre:capCrossPull d ε ⁻¹' actualCapsule d D ε=capNormalizedRegion d D ε:=by ext p;exact cap_cross_pull_mem d hε hD p
  rw [hPre] at H
  rw [←H]
  simp only [smul_eq_mul]
  field_simp
#print axioms cap_cross_pull_mem
#print axioms cap_cross_pull_map
#print axioms cap_normalized_bulk_integral
end RobinFull
