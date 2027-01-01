import RobinFiniteWallVariation
noncomputable section
open Set Filter MeasureTheory Metric
open scoped NNReal ENNReal Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 900000
theorem polar_region_integral_real (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {F : Point dim→ℝ} (hF : Continuous F) :
    (∫ x in K.carrier,F x)=∫ θ : Sphere dim,∫ r in Ioo (0:ℝ) (radialRadius K c θ),
      r^(dim-1)*F (c+r•θ.val) ∂volume ∂sphereMeasure dim := by
  have hI : Integrable (K.carrier.indicator F) := by
    rw [integrable_indicator_iff K.open_carrier.measurableSet]
    exact (cont_memLp_bounded_region K.compactClosure subset_closure K.open_carrier.measurableSet hF).integrable (by norm_num)
  rw [←integral_indicator K.open_carrier.measurableSet,polar_full_integral_iterated c (hF.measurable.indicator K.open_carrier.measurableSet) hI]
  apply integral_congr_ae
  filter_upwards with θ
  rw [polar_radial_real (fun r=>K.carrier.indicator F (c+r•θ.val))]
  rw [←Measure.restrict_restrict_of_subset (show Ioo 0 (radialRadius K c θ)⊆Ioi 0 from fun _ h=>h.1),
    ←integral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  change r^(dim-1)*K.carrier.indicator F (c+r•θ.val)=_
  by_cases h : r<radialRadius K c θ
  · rw [indicator_of_mem (show r∈Ioo 0 (radialRadius K c θ) from ⟨hr,h⟩),
      indicator_of_mem ((radial_mem_iff K hc θ hr.le).2 h)]
  · rw [indicator_of_notMem (show r∉Ioo 0 (radialRadius K c θ) from fun hh=>h hh.2),
      indicator_of_notMem (show c+r•θ.val∉K.carrier from fun hh=>h ((radial_mem_iff K hc θ hr.le).1 hh)),mul_zero]
theorem polar_region_volume_real (K : Region dim) {c : Point dim} (hc : c∈K.carrier) (hd : 0<dim) :
    (BulkMeasure K.carrier).real univ=
      ∫ θ : Sphere dim,(radialRadius K c θ)^dim/(dim:ℝ) ∂sphereMeasure dim := by
  have H := polar_region_integral_real K hc (F:=fun _=>1) continuous_const
  simp only [integral_const,smul_eq_mul,mul_one] at H
  rw [H]
  apply integral_congr_ae
  filter_upwards with θ
  have hr := radial_radius_pos K hc θ
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le hr.le]
  rw [integral_pow]
  have hd' : dim-1+1=dim := by omega
  rw [hd',zero_pow hd.ne',sub_zero]
  congr 1
  exact_mod_cast hd'
#print axioms polar_region_integral_real
#print axioms polar_region_volume_real
end RobinFull
