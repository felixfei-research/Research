import RobinActualAbsolute
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal InnerProductSpace Topology
namespace RobinFull
variable {X : Type*} [MeasurableSpace X]
theorem lp_abs_cauchy (m : Measure X) (u v : Lp ℝ 2 m) :
    (∫ z,|u z*v z| ∂m)≤‖u‖*‖v‖ := by
  have H := real_inner_le_norm (absLp m u) (absLp m v)
  rw [absLp_norm,absLp_norm] at H
  have he : ⟪absLp m u,absLp m v⟫_ℝ=∫ z,|u z*v z| ∂m := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [absLp_ae m u,absLp_ae m v] with z hu hv
    rw [hu,hv,abs_mul]
    change |v z| * |u z|=_
    ring
  rwa [he] at H
#print axioms lp_abs_cauchy
end RobinFull
