import RobinInwardDilation
import SteklovL2FatouStrong
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 2000000

theorem dilation_memLp (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) {f : Point dim→ℝ} (hf : MemLp f 2 (BulkMeasure K.carrier)) :
    MemLp (f ∘ dilation c s) 2 (BulkMeasure K.carrier) :=
  ((hf.smul_measure ENNReal.ofReal_ne_top).mono_measure (dilation_restrict_volume_le K hc hs hs1)).comp_of_map
    (dilation_continuous c s).measurable.aemeasurable

theorem dilation_L2norm (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) {f : Point dim→ℝ}
    (hf : MemLp f 2 (BulkMeasure K.carrier)) :
    ‖(dilation_memLp K hc hs hs1 hf).toLp (f ∘ dilation c s)‖≤
      Real.sqrt ((s^dim)⁻¹)*‖hf.toLp f‖ := by
  let μ:=BulkMeasure K.carrier
  let T:=dilation c s
  let g:=fun z=>ENNReal.ofReal ((f z)^2)
  have hg : AEMeasurable g (Measure.map T μ) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hf.smul_measure ENNReal.ofReal_ne_top).mono_measure (dilation_restrict_volume_le K hc hs hs1)).aestronglyMeasurable.aemeasurable.pow_const 2)
  have H : (∫⁻ z,g (T z) ∂μ)≤ENNReal.ofReal (s^dim)⁻¹*∫⁻ z,g z ∂μ := by
    rw [←lintegral_map' hg (dilation_continuous c s).measurable.aemeasurable]
    apply (lintegral_mono' (dilation_restrict_volume_le K hc hs hs1) (fun _=>le_rfl : g≤g)).trans_eq
    exact lintegral_smul_measure (ENNReal.ofReal (s^dim)⁻¹) g
  change (∫⁻ z,ENNReal.ofReal (((f ∘ T) z)^2) ∂μ)≤ENNReal.ofReal (s^dim)⁻¹*
    ∫⁻ z,ENNReal.ofReal ((f z)^2) ∂μ at H
  rw [←SharpSteklov.steklov_memLp_norm_lintegral (dilation_memLp K hc hs hs1 hf),←SharpSteklov.steklov_memLp_norm_lintegral hf] at H
  have h' := ENNReal.toReal_mono (by finiteness) H
  simp only [ENNReal.toReal_pow,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hs.le _))] at h'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (inv_nonneg.mpr (pow_nonneg hs.le _))]
  exact h'

theorem dilation_ae_congr (K : Region dim) {c : Point dim} (hc : c∈K.carrier)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) {f g : Point dim→ℝ}
    (hfg : f=ᵐ[BulkMeasure K.carrier]g) :
    f ∘ dilation c s =ᵐ[BulkMeasure K.carrier] g ∘ dilation c s := by
  have hAc : Measure.map (dilation c s) (BulkMeasure K.carrier) ≪ BulkMeasure K.carrier :=
    (Measure.absolutelyContinuous_of_le (dilation_restrict_volume_le K hc hs hs1)).trans Measure.smul_absolutelyContinuous
  exact (show Measure.QuasiMeasurePreserving (dilation c s) (BulkMeasure K.carrier) (BulkMeasure K.carrier) from
    ⟨(dilation_continuous c s).measurable,hAc⟩).ae_eq_comp hfg

#print axioms dilation_memLp
#print axioms dilation_L2norm
#print axioms dilation_ae_congr
end RobinFull
