import RobinPolarVolume

noncomputable section
open Set Metric MeasureTheory Filter
open scoped NNReal ENNReal Pointwise Topology
namespace RobinFull
variable {dim : ℕ} [Nontrivial (Point dim)]

theorem polar_region_iterated (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    (F : Point dim → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ x in K.carrier,F x) =
      ∫⁻ θ : Sphere dim, ∫⁻ r in Ioo (0:ℝ) (radialRadius K c θ),
        ENNReal.ofReal (r^(dim-1)) * F (c+r • θ.val) ∂volume ∂sphereMeasure dim := by
  rw [polar_region_lintegral K hc F hF]
  classical
  have hm : Measurable (fun p : Sphere dim × Ioi (0:ℝ) =>
    if p.2.val < radialRadius K c p.1 then F (c+p.2.val • p.1.val) else 0) := by
    apply Measurable.ite
    · exact measurableSet_lt (measurable_subtype_coe.comp measurable_snd)
        ((radial_radius_continuous K hc).measurable.comp measurable_fst)
    · exact hF.comp (by fun_prop)
    · exact measurable_const
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro θ
  have hmi : Measurable (fun r : Ioi (0:ℝ) => if r.val<radialRadius K c θ then F (c+r.val • θ.val) else 0) :=
    hm.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ r : Ioi (0:ℝ), (if r.val<radialRadius K c θ then F (c+r.val • θ.val) else 0) ∂Measure.volumeIoiPow (dim-1)) = _
  unfold Measure.volumeIoiPow
  have hρ : Measurable (fun r : Ioi (0:ℝ) => ENNReal.ofReal (r.val^(dim-1))) := ENNReal.measurable_ofReal.comp (measurable_subtype_coe.pow_const _)
  rw [lintegral_withDensity_eq_lintegral_mul (Measure.comap Subtype.val volume) hρ hmi]
  change (∫⁻ r : Ioi (0:ℝ), ENNReal.ofReal (r.val^(dim-1)) * (if r.val<radialRadius K c θ then F (c+r.val • θ.val) else 0) ∂(volume.comap Subtype.val)) = _
  rw [lintegral_subtype_comap (μ:=volume) measurableSet_Ioi
    (fun r : ℝ => ENNReal.ofReal (r^(dim-1)) * (if r<radialRadius K c θ then F (c+r • θ.val) else 0))]
  rw [show (fun r : ℝ => ENNReal.ofReal (r^(dim-1)) * (if r<radialRadius K c θ then F (c+r • θ.val) else 0)) =
    (Iio (radialRadius K c θ)).indicator (fun r => ENNReal.ofReal (r^(dim-1)) * F (c+r • θ.val)) by
      funext r
      by_cases hr : r<radialRadius K c θ <;> simp [hr]]
  rw [lintegral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio,inter_comm]
  rfl

#print axioms polar_region_iterated
end RobinFull
