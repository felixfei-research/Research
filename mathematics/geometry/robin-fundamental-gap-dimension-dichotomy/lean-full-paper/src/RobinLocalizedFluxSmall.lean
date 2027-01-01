import RobinAnisotropicFlux
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace ContDiff
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1400000
theorem affine_test_integral {f:ℝ→ℝ} (hf:Measurable f) (c r:ℝ) (hr:0<r) :
    (∫ x,f ((x-c)/r))=r*(∫ x,f x) := by
  have hSub:= (measurePreserving_sub_right (volume:Measure ℝ) c).integral_comp
    ((Homeomorph.addRight (-c)).toMeasurableEquiv.measurableEmbedding) (fun x:ℝ=>f (r⁻¹*x))
  change (∫ x,f (r⁻¹*(x+ -c)))=∫ x,f (r⁻¹*x) at hSub
  have hEq : (fun x:ℝ=>f ((x-c)/r))=(fun x=>f (r⁻¹*(x+ -c))) :=by funext x;congr 1;ring
  rw [hEq,hSub,←integral_map (show AEMeasurable (fun x:ℝ=>r⁻¹*x) volume from (measurable_const.mul measurable_id).aemeasurable) hf.aestronglyMeasurable,
    Real.map_volume_mul_left (inv_ne_zero hr.ne'),integral_smul_measure,inv_inv,abs_of_pos hr,ENNReal.toReal_ofReal hr.le,smul_eq_mul]
theorem localized_flux_small (K:DiameterAlignedBody) {β E₁ E₂:ℝ} (hβ:0<β)
    {u v:H1 (alignedRobinRegion K)} (hu:WeakRobinEigen (alignedRobinCentered K) β E₁ u)
    (hv:WeakRobinEigen (alignedRobinCentered K) β E₂ v)
    (hU:‖H1Mass (alignedRobinRegion K) u‖=1) (hV:‖H1Mass (alignedRobinRegion K) v‖=1)
    {g:ℝ→ℝ} (hg:ContDiff ℝ ∞ g) (hc:HasCompactSupport g) :
    |∫ z,g (euclideanX z)*planarFluxField (localizedRegion K β hβ) (localizedLift K β hβ u) (localizedLift K β hβ v) z
      ∂BulkMeasure (localizedRegion K β hβ).carrier|≤(alignedLocalizationRadius K β)^2*|E₂-E₁| *(∫ x,|g x|) := by
  let J:=alignedRobinRegion K
  let c:=localizedCenter K β hβ
  let r:=alignedLocalizationRadius K β
  let e:=alignedThickness K
  have hr:0<r:=aligned_localization_radius_pos K hβ
  have he:0<e:=(aligned_thickness_spec K).2.1
  let f (x:ℝ):=g ((x-c)/r)
  have hf:ContDiff ℝ ∞ f:=hg.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hfc:HasCompactSupport f:=by
    let U:ℝ≃ₜℝ:=(Homeomorph.addRight (-c)).trans (Homeomorph.mulLeft₀ r⁻¹ (inv_ne_zero hr.ne'))
    have H:=hc.comp_homeomorph U
    convert H using 1
    funext x
    change g ((x-c)/r)=g (r⁻¹*(x+ -c))
    congr 1;ring
  have H:=anisotropic_flux_test_scale J c r e hr he u v hg.continuous.measurable
  change |∫ z,g (euclideanX z)*planarFluxField (anisotropicRegion J c r e hr he)
      (anisotropicNormalizedH1 J c r e hr he u) (anisotropicNormalizedH1 J c r e hr he v) z
      ∂BulkMeasure (anisotropicRegion J c r e hr he).carrier|≤_
  rw [H,abs_mul,abs_of_pos hr]
  obtain ⟨C,hC,hfB⟩:=continuous_compact_abs_bound hf.continuous hfc
  change r*|∫ z,f (z 0)*planarFluxField J u v z ∂BulkMeasure J.carrier|≤_
  rw [planar_slice_test J (planar_flux_field_integrable J u v) f hf.continuous.measurable C hfB]
  have Hf:=planar_flux_normalized_bound (alignedRobinCentered K) hu hv hU hV hf hfc
  have hI: (∫ x,|f x|)=r*(∫ x,|g x|):=affine_test_integral (continuous_abs.comp hg.continuous).measurable c r hr
  rw [hI] at Hf
  exact (mul_le_mul_of_nonneg_left Hf hr.le).trans_eq (by change r*(_*(r*_))=r^2*_*_;ring)
#print axioms affine_test_integral
#print axioms localized_flux_small
end RobinFull
