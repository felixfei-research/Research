import RobinScaleSurface
import RobinScaleBulk
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]

theorem scale_bulk_inverse_measure (K : Region dim) (a : ℝ) (ha : 0<a) :
    Measure.map (fun z : Point dim=>a⁻¹•z) (BulkMeasure (scaledRegion K a ha).carrier)=
      ENNReal.ofReal (a^dim) • BulkMeasure K.carrier := by
  have h := scale_bulk_measure (scaledRegion K a ha) a⁻¹ (inv_pos.mpr ha)
  have he : (scaledRegion (scaledRegion K a ha) a⁻¹ (inv_pos.mpr ha)).carrier=K.carrier := by
    change a⁻¹ • (a • K.carrier)=K.carrier
    rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  rw [he,inv_pow,inv_inv] at h
  exact h

theorem scale_surface_inverse_measure (K : CenteredRegion dim) (a : ℝ) (ha : 0<a) (hd : 0<dim) :
    Measure.map (fun z : Point dim=>a⁻¹•z) (surfaceMeasure (scaledCentered K a ha))=
      ENNReal.ofReal (a^(dim-1)) • surfaceMeasure K := by
  ext s hs
  rw [Measure.map_apply (measurable_const_smul a⁻¹) hs,Measure.smul_apply]
  have H := scaled_surface_lintegral K a ha hd
    (fun z=>s.indicator (fun _=>1:Point dim→ℝ≥0∞) (a⁻¹•z))
    ((measurable_const.indicator hs).comp (measurable_const_smul a⁻¹))
  have H0 : (fun z : Point dim=>s.indicator (fun _=>1:Point dim→ℝ≥0∞) (a⁻¹•z)) =
      ((fun z : Point dim=>a⁻¹•z) ⁻¹' s).indicator (fun _=>1:Point dim→ℝ≥0∞) := by
    funext z
    by_cases hz:a⁻¹•z∈s <;> simp [hz]
  rw [H0,lintegral_indicator (measurable_const_smul a⁻¹ hs),lintegral_const,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,one_mul] at H
  have H2 : (fun x : Point dim=>((fun x : Point dim=>a⁻¹•x) ⁻¹' s).indicator (fun _=>1:Point dim→ℝ≥0∞) (a•x)) = s.indicator (fun _=>1) := by
    funext x
    by_cases hx:x∈s <;> simp [hx,inv_smul_smul₀ ha.ne']
  rw [H2] at H
  rw [lintegral_indicator hs,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,one_mul] at H
  exact H

#print axioms scale_bulk_inverse_measure
#print axioms scale_surface_inverse_measure
end RobinFull
