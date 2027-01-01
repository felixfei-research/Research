import RobinShellReparameter
import RobinGaugeSphereAE
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Pointwise Topology Interval
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]

def shellSet (K : Region dim) (c : Point dim) (ε : ℝ) := {x : Point dim | 1-ε<centeredGauge K c x ∧ centeredGauge K c x<1}

theorem shell_flux_integrable (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (ε : ℝ) (v : Point dim) {φ : Point dim→ℝ} (hφ : Continuous φ) :
    Integrable ((shellSet K c ε).indicator (fun x=>fderiv ℝ (radialGauge K c) (x-c) v * φ x)) := by
  have hS : MeasurableSet (shellSet K c ε) :=
    (centered_gauge_continuous K hc).measurable measurableSet_Ioo
  have hsub : shellSet K c ε ⊆ K.carrier := fun x hx=>(centered_gauge_interior K hc x).1 hx.2
  have hF : Measurable (fun x=>fderiv ℝ (radialGauge K c) (x-c) v * φ x) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp ((measurable_fderiv ℝ (radialGauge K c)).comp (by fun_prop : Measurable (fun x : Point dim=>x-c)))).mul hφ.measurable
  rw [integrable_indicator_iff hS]
  apply IntegrableOn.mono_set _ hsub
  obtain ⟨C,hC,hDG⟩ := radial_gauge_deriv_uniform K hc
  obtain ⟨M,hM⟩ := (K.compactClosure.image hφ).isBounded.exists_norm_le
  letI : IsFiniteMeasure (BulkMeasure K.carrier) := inferInstance
  apply Integrable.of_bound hF.aestronglyMeasurable (C*‖v‖*M)
  filter_upwards [ae_restrict_mem K.open_carrier.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul (((fderiv ℝ (radialGauge K c) (x-c)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hDG _) (norm_nonneg _)))
    (hM _ (mem_image_of_mem φ (subset_closure hx))) (norm_nonneg _) (by positivity)

theorem shell_flux_polar (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {ε : ℝ} (hε1 : ε<1) (v : Point dim) {φ : Point dim→ℝ} (hφ : Continuous φ) :
    (∫ x in shellSet K c ε,fderiv ℝ (radialGauge K c) (x-c) v * φ x) =
    ∫ θ : Sphere dim, ∫ r in Ioo ((1-ε)*radialRadius K c θ) (radialRadius K c θ),
      r^(dim-1)*(fderiv ℝ (radialGauge K c) θ.val v * φ (c+r•θ.val)) ∂volume ∂sphereMeasure dim := by
  have hS : MeasurableSet (shellSet K c ε) :=
    (centered_gauge_continuous K hc).measurable measurableSet_Ioo
  have hF : Measurable (fun x=>fderiv ℝ (radialGauge K c) (x-c) v * φ x) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous.measurable.comp ((measurable_fderiv ℝ (radialGauge K c)).comp (by fun_prop : Measurable (fun x : Point dim=>x-c)))).mul hφ.measurable
  rw [←integral_indicator hS,polar_full_integral_iterated c (hF.indicator hS) (shell_flux_integrable K hc ε v hφ)]
  apply integral_congr_ae
  filter_upwards [gauge_sphere_ae_diff K hc] with θ hθ
  rw [show shellSet K c ε = {x : Point dim | 1-ε<centeredGauge K c x ∧ centeredGauge K c x<1} from rfl,
    polar_shell_interval K hc θ hε1]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro r hr
  have hpos : 0<r := (mul_pos (sub_pos.mpr hε1) (radial_radius_pos K hc θ)).trans hr.1
  dsimp only
  rw [add_sub_cancel_left,gauge_fderiv_scale K c θ.val hpos hθ]

#print axioms shell_flux_integrable
#print axioms shell_flux_polar
end RobinFull
