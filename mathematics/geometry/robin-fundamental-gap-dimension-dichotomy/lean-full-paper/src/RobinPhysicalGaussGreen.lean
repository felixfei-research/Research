import RobinShellAngularLimit
noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Pointwise Topology Interval
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]
set_option maxHeartbeats 3000000

theorem shell_sample_product_integrable (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (v : Point dim) {φ : Point dim→ℝ} (hφ : Continuous φ) {ε : ℝ} (hε : ε∈Icc (0:ℝ) 1) :
    Integrable (fun p : Sphere dim × ℝ=>shellSample K c v φ ε p.1 p.2)
      ((sphereMeasure dim).prod (volume.restrict (Ioo (0:ℝ) 1))) := by
  obtain ⟨C,hC,hbound⟩:=shell_sample_bound K hc v hφ
  letI : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top)⟩
  apply Integrable.of_bound (shell_sample_measurable K hc v hφ ε).aestronglyMeasurable C
  have H : ∀ᵐ p : Sphere dim × ℝ ∂((sphereMeasure dim).prod (volume.restrict (Ioo (0:ℝ) 1))),p.2∈Ioo (0:ℝ) 1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioo)).2
    exact ae_of_all _ fun _=>ae_restrict_mem measurableSet_Ioo
  filter_upwards [H] with p hp
  exact hbound ε hε p.1 p.2 hp

theorem shell_sample_integral_limit (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (v : Point dim) {φ : Point dim→ℝ} (hφ : Continuous φ) :
    Tendsto (fun ε : ℝ=>∫ p : Sphere dim × ℝ,shellSample K c v φ ε p.1 p.2
      ∂((sphereMeasure dim).prod (volume.restrict (Ioo (0:ℝ) 1)))) (𝓝[>](0:ℝ))
      (𝓝 (∫ p : Sphere dim × ℝ,shellSample K c v φ 0 p.1 p.2
      ∂((sphereMeasure dim).prod (volume.restrict (Ioo (0:ℝ) 1))))) := by
  obtain ⟨C,hC,hbound⟩:=shell_sample_bound K hc v hφ
  letI : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt (isCompact_Icc.measure_lt_top)⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>C)
  · exact Eventually.of_forall (fun ε=>(shell_sample_measurable K hc v hφ ε).aestronglyMeasurable)
  · have he : ∀ᶠ ε : ℝ in 𝓝[>](0:ℝ), ε∈Icc (0:ℝ) 1 := by
      filter_upwards [(self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>](0:ℝ), ε∈Ioi 0),
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with ε h0 h1
      exact ⟨h0.le,h1.le⟩
    filter_upwards [he] with ε hε
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le ((shell_sample_measurable K hc v hφ ε).norm) measurable_const)).2
    exact ae_of_all _ fun θ=>by
      filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioo] with t ht
      exact hbound ε hε θ t ht
  · exact integrable_const C
  · exact ae_of_all _ fun p=>(shell_sample_point_limit K c v hφ p.1 p.2).mono_left nhdsWithin_le_nhds

theorem shell_sample_zero_integral (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (hd : 0<dim) (v : Point dim) {φ : Point dim→ℝ} (hφ : Continuous φ) :
    (∫ p : Sphere dim × ℝ,shellSample K c v φ 0 p.1 p.2
      ∂((sphereMeasure dim).prod (volume.restrict (Ioo (0:ℝ) 1)))) =
    ∫ θ : Sphere dim,radialRadius K c θ^dim*(fderiv ℝ (radialGauge K c) θ.val v*φ (radialBoundary K c θ))
      ∂sphereMeasure dim := by
  rw [integral_prod _ (shell_sample_product_integrable K hc v hφ (by norm_num))]
  apply integral_congr_ae
  filter_upwards with θ
  have H : (fun t : ℝ=>shellSample K c v φ 0 θ t)=fun _=>radialRadius K c θ^dim*
      (fderiv ℝ (radialGauge K c) θ.val v*φ (radialBoundary K c θ)) := by
    funext t
    simp only [shellSample,sub_zero,zero_mul,add_zero,mul_one,radialBoundary]
    rw [←mul_assoc,←pow_succ',show dim-1+1=dim by omega]
  rw [H,integral_const]
  unfold Measure.real
  rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]
  norm_num

theorem physical_gauss_green_radial (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (hd : 0<dim) (v : Point dim) {φ : Point dim→ℝ} {C : ℝ≥0}
    (hφ : LipschitzWith C φ) (hφc : HasCompactSupport φ)
    (hD : Integrable (fun x=>lineDeriv ℝ φ x v)) :
    (∫ x in K.carrier,lineDeriv ℝ φ x v) =
    ∫ θ : Sphere dim,radialRadius K c θ^dim*(fderiv ℝ (radialGauge K c) θ.val v*φ (radialBoundary K c θ))
      ∂sphereMeasure dim := by
  have HA:=shell_cutoff_integral_limit K hc hD
  have HB:=shell_sample_integral_limit K hc v hφ.continuous
  rw [shell_sample_zero_integral K hc hd v hφ.continuous] at HB
  have hEq : (fun ε : ℝ=>∫ x,shellCutoff K c ε x*lineDeriv ℝ φ x v) =ᶠ[𝓝[>](0:ℝ)]
      fun ε=>∫ p : Sphere dim × ℝ,shellSample K c v φ ε p.1 p.2
        ∂((sphereMeasure dim).prod (volume.restrict (Ioo (0:ℝ) 1))) := by
    filter_upwards [(self_mem_nhdsWithin : ∀ᶠ ε : ℝ in 𝓝[>](0:ℝ), ε∈Ioi 0),
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with ε h0 h1
    rw [shell_green_identity K hc h0 h1 hφ hφc v]
    change ε⁻¹ * (∫ x in shellSet K c ε,fderiv ℝ (radialGauge K c) (x-c) v * φ x)=_
    rw [shell_flux_polar K hc h1 v hφ.continuous,←integral_const_mul,
      integral_prod _ (shell_sample_product_integrable K hc v hφ.continuous ⟨h0.le,h1.le⟩)]
    apply integral_congr_ae
    filter_upwards with θ
    rw [normalized_shell_integral (radialRadius K c θ) ε (radial_radius_pos K hc θ) h0]
    unfold shellSample
    rw [←integral_const_mul]
  exact tendsto_nhds_unique (HA.congr' hEq) HB

#print axioms physical_gauss_green_radial
end RobinFull
