import SteklovInwardDilation
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace SharpSteklov
set_option maxHeartbeats 2000000

theorem steklov_dilation_memLp (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) {f : Plane→ℝ} (hf : MemLp f 2 (steklovInteriorVolume K)) :
    MemLp (f ∘ steklovDilation c s) 2 (steklovInteriorVolume K) :=
  ((hf.smul_measure ENNReal.ofReal_ne_top).mono_measure (steklov_dilation_restrict_volume_le K hc hs hs1)).comp_of_map
    (steklov_dilation_continuous c s).measurable.aemeasurable

theorem steklov_dilation_L2norm (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) {f : Plane→ℝ}
    (hf : MemLp f 2 (steklovInteriorVolume K)) :
    ‖(steklov_dilation_memLp K hc hs hs1 hf).toLp (f ∘ steklovDilation c s)‖≤
      s⁻¹*‖hf.toLp f‖ := by
  let μ:=steklovInteriorVolume K
  let T:=steklovDilation c s
  let g:=fun z=>ENNReal.ofReal ((f z)^2)
  have hg : AEMeasurable g (Measure.map T μ) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hf.smul_measure ENNReal.ofReal_ne_top).mono_measure (steklov_dilation_restrict_volume_le K hc hs hs1)).aestronglyMeasurable.aemeasurable.pow_const 2)
  have H : (∫⁻ z,g (T z) ∂μ)≤ENNReal.ofReal (s^2)⁻¹*∫⁻ z,g z ∂μ := by
    rw [←lintegral_map' hg (steklov_dilation_continuous c s).measurable.aemeasurable]
    apply (lintegral_mono' (steklov_dilation_restrict_volume_le K hc hs hs1) (fun _=>le_rfl : g≤g)).trans_eq
    exact lintegral_smul_measure (ENNReal.ofReal (s^2)⁻¹) g
  change (∫⁻ z,ENNReal.ofReal (((f ∘ T) z)^2) ∂μ)≤ENNReal.ofReal (s^2)⁻¹*
    ∫⁻ z,ENNReal.ofReal ((f z)^2) ∂μ at H
  rw [←steklov_memLp_norm_lintegral (steklov_dilation_memLp K hc hs hs1 hf),←steklov_memLp_norm_lintegral hf] at H
  have h' := ENNReal.toReal_mono (by finiteness) H
  simp only [ENNReal.toReal_pow,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg s))] at h'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,inv_pow]
  exact h'

theorem steklov_dilation_ae_congr (K : DiameterAlignedBody) {c : Plane} (hc : c∈interior K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) {f g : Plane→ℝ}
    (hfg : f=ᵐ[steklovInteriorVolume K]g) :
    f ∘ steklovDilation c s =ᵐ[steklovInteriorVolume K] g ∘ steklovDilation c s := by
  have hAc : Measure.map (steklovDilation c s) (steklovInteriorVolume K) ≪ steklovInteriorVolume K :=
    (Measure.absolutelyContinuous_of_le (steklov_dilation_restrict_volume_le K hc hs hs1)).trans Measure.smul_absolutelyContinuous
  exact (show Measure.QuasiMeasurePreserving (steklovDilation c s) (steklovInteriorVolume K) (steklovInteriorVolume K) from
    ⟨(steklov_dilation_continuous c s).measurable,hAc⟩).ae_eq_comp hfg

#print axioms steklov_dilation_memLp
#print axioms steklov_dilation_L2norm
#print axioms steklov_dilation_ae_congr
end SharpSteklov
