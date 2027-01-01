import RobinCrossCutPerimeter
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology
namespace RobinFull
set_option maxHeartbeats 800000
theorem actual_cross_cut_pressure (k : ℕ) {a : ℝ} (ha0 : 0≤a) (ha : a≤1/10) :
    physicalRatio (crossCutCentered k a ha)=RobinGap.ratio (k+2) a := by
  unfold physicalRatio RobinGap.ratio
  rw [cross_cut_perimeter_real k ha0 ha]
  change ((8-4*(2-Real.sqrt 2)*a)*2^k+(4-2*a^2)*(k:ℝ)*2^k)/
      (BulkMeasure (crossCutRegion k a ha).carrier).real univ=_
  rw [cross_cut_volume_real k ha0 ha]
  have hp : 0<4-2*a^2 := by nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha)]
  have h2 : (2:ℝ)^k≠0 := pow_ne_zero _ (by norm_num)
  field_simp
  ring
#print axioms actual_cross_cut_pressure
end RobinFull
