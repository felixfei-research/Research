import RobinThinReflection
import RobinMollifierStrong
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
set_option maxHeartbeats 700000
theorem thin_axial_level_null (k : ℕ) (x : ℝ) :
    (volume : Measure (Point (k+3))) {z | z 0=x}=0 := by
  let E:=RobinCapsule.splitCoordinates (k+1)
  have H : E ⁻¹' ({x}×ˢ(univ : Set (Point (k+2))))={z : Point (k+3) | z 0=x} := by
    ext z
    simp [E]
    rfl
  rw [←H,(RobinCapsule.splitCoordinates_preserves (k+1)).measure_preimage (measurableSet_singleton x |>.prod MeasurableSet.univ).nullMeasurableSet]
  change ((volume : Measure ℝ).prod (volume : Measure (Point (k+2)))) ({x}×ˢuniv)=0
  rw [Measure.prod_prod,Real.volume_singleton,zero_mul]
theorem thin_axial_level_ae_ne (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) (x : ℝ) :
    ∀ᵐ z ∂BulkMeasure (thinPhysicalRegion k D ε hD hε).carrier,z 0≠x := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simpa using thin_axial_level_null k x
theorem thin_axial_abs_level_ae_ne (k : ℕ) (D ε : ℝ) (hD : 0<D) (hε : 0<ε) (x : ℝ) :
    ∀ᵐ z ∂BulkMeasure (thinPhysicalRegion k D ε hD hε).carrier,|z 0|≠x := by
  filter_upwards [thin_axial_level_ae_ne k D ε hD hε x,thin_axial_level_ae_ne k D ε hD hε (-x)] with z h1 h2
  intro H
  by_cases hp : 0≤z 0
  · exact h1 ((abs_of_nonneg hp).symm.trans H)
  · rw [abs_of_neg (lt_of_not_ge hp)] at H
    exact h2 (by linarith)
theorem robin_moll_radius_right : Tendsto (robinMollRadius 1) atTop (𝓝[>](0:ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨robin_moll_radius_tendsto 1,Eventually.of_forall (robin_moll_radius_pos zero_lt_one)⟩
#print axioms thin_axial_level_null
#print axioms thin_axial_level_ae_ne
#print axioms thin_axial_abs_level_ae_ne
#print axioms robin_moll_radius_right
end RobinFull
