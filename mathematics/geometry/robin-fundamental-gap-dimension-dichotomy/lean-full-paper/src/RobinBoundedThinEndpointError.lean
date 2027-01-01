import RobinAlignedTraceDeficitBound
import RobinAlignedEndpointH1
import RobinConstantH1
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace
namespace RobinFull
open SharpSteklov
set_option maxHeartbeats 1000000
theorem aligned_bulk_area_le (K : DiameterAlignedBody) :
    (BulkMeasure (alignedRobinRegion K).carrier).real univ≤alignedThickness K := by
  have H:=aligned_axial_bulk_readout K (g:=fun _=>1) continuous_const
  simp only [one_pow,mul_one,integral_const,smul_eq_mul,mul_one] at H
  rw [H]
  have hInt : Integrable K.width (volume.restrict (Ioo (0:ℝ) 1)) := by
    have hF:=cont_memLp_bounded_region (alignedRobinRegion K).compactClosure subset_closure (alignedRobinRegion K).open_carrier.measurableSet (u:=fun _=>1) continuous_const
    have hI:=aligned_slice_integrability K hF.integrable_sq
    apply hI.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [integral_const,one_pow,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (aligned_width_positive K hx).le),smul_eq_mul,mul_one]
    rfl
  have hh : (∫ x in Ioo (0:ℝ) 1,K.width x)≤∫ _ in Ioo (0:ℝ) 1,alignedThickness K := by
    apply integral_mono_ae hInt (integrable_const _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (aligned_thickness_spec K).2.2 x ⟨hx.1.le,hx.2.le⟩
  simpa [integral_const,Measure.real,Real.volume_Ioo] using hh
theorem aligned_endpoint_deriv_pair_bound (K : DiameterAlignedBody) (u : H1 (alignedRobinRegion K))
    {g : ℝ→ℝ} (hg : Measurable g) {C : ℝ} (hC : 0≤C) (hb : ∀ x,|g x|≤C) :
    |∫ z,alignedEndpointDerivCoeff K g z*partialMap (alignedRobinRegion K).carrier 1 u.val z ∂BulkMeasure (alignedRobinRegion K).carrier|≤
      C*Real.sqrt (alignedThickness K)*‖partialMap (alignedRobinRegion K).carrier 1 u.val‖ := by
  let J:=alignedRobinRegion K
  let μ:=BulkMeasure J.carrier
  let p:=partialMap J.carrier 1 u.val
  have hB : MemLp (alignedEndpointDerivCoeff K g) 2 μ :=
    MemLp.of_bound (aligned_endpoint_deriv_measurable K hg).aestronglyMeasurable _ (by
      filter_upwards [ae_restrict_mem J.open_carrier.measurableSet] with z hz
      exact aligned_endpoint_deriv_bound K hb hz)
  let B:=hB.toLp (alignedEndpointDerivCoeff K g)
  have hBn : ‖B‖≤C*Real.sqrt (alignedThickness K) := by
    have hI:=hB.integrable_sq
    have H : (∫ z,alignedEndpointDerivCoeff K g z ^ 2 ∂μ)≤∫ _ ,C^2 ∂μ:=by
      apply integral_mono_ae hI (integrable_const _)
      filter_upwards [ae_restrict_mem J.open_carrier.measurableSet] with z hz
      have L:=pow_le_pow_left₀ (abs_nonneg _) (aligned_endpoint_deriv_bound K hb hz) 2
      simpa only [sq_abs] using L
    rw [integral_const,smul_eq_mul,←real_memLp_norm_sq_integral hB] at H
    have L:=mul_le_mul_of_nonneg_right (aligned_bulk_area_le K) (sq_nonneg C)
    apply le_of_sq_le_sq _ (mul_nonneg hC (Real.sqrt_nonneg _))
    rw [mul_pow,Real.sq_sqrt (aligned_thickness_spec K).2.1.le]
    nlinarith
  rw [←fixed_memLp_inner hB]
  exact (abs_real_inner_le_norm B p).trans (mul_le_mul_of_nonneg_right hBn (norm_nonneg _))
#print axioms aligned_bulk_area_le
#print axioms aligned_endpoint_deriv_pair_bound
end RobinFull
