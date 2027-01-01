import RobinDilationPointGap
import SteklovDilationGapIntegrated

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal Interval
namespace RobinFull
variable {dim : ℕ}

theorem smooth_dilation_L2gap (K : Region dim) {c : Point dim}
    (hc : c∈K.carrier) {R : ℝ} (hR : 0≤R) (hRadius : ∀ z∈K.carrier, ‖z-c‖≤R)
    {u : Point dim → ℝ} (hu : ContDiff ℝ 1 u)
    {s : ℝ} (hs : 1/2≤s) (hs1 : s<1) :
    (∫⁻ z in K.carrier,ENNReal.ofReal ((u z-u (dilation c s z))^2)) ≤
      ENNReal.ofReal (R^2*2^dim*(1-s)^2)*smoothEnergy K u := by
  have hs0 : 0≤1-s := by linarith
  let μ := BulkMeasure K.carrier
  let ν := (volume : Measure ℝ).restrict (Ioo s 1)
  let F : Point dim × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal (gradientSq u (dilation c p.2 p.1))
  have hF : Measurable F := by
    apply (ENNReal.measurable_ofReal.comp (gradient_sq_continuous hu).measurable).comp
    unfold dilation
    fun_prop
  have Hpt (z : Point dim) (hz : z∈K.carrier) :
      ENNReal.ofReal ((u z-u (dilation c s z))^2)≤
        ENNReal.ofReal (R^2*(1-s))*(∫⁻ t in Ioo s 1,F (z,t)) := by
    have H := ENNReal.ofReal_le_ofReal (dilation_smooth_point_gap hR (hRadius z hz) hu hs1)
    have hC : Continuous (fun t => gradientSq u (dilation c t z)) :=
      (gradient_sq_continuous hu).comp (by unfold dilation; fun_prop)
    rw [ENNReal.ofReal_mul (by positivity : 0≤R^2*(1-s)),
      SharpSteklov.steklov_interval_lintegral_nonneg hs1.le _ hC (fun t _ => gradient_sq_nonneg _ _)] at H
    exact H
  calc
    _ ≤ ∫⁻ z in K.carrier,ENNReal.ofReal (R^2*(1-s))*(∫⁻ t in Ioo s 1,F (z,t)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) K.open_carrier.measurableSet] with z hz
      exact Hpt z hz
    _ = ENNReal.ofReal (R^2*(1-s))*(∫⁻ t in Ioo s 1, ∫⁻ z in K.carrier,F (z,t)) := by
      rw [lintegral_const_mul _ (hF.lintegral_prod_right' (ν:=ν)),
        lintegral_lintegral (μ:=μ) (ν:=ν) (f:=fun z t=>F (z,t)) hF.aemeasurable,
        lintegral_prod_symm _ hF.aemeasurable]
    _ ≤ ENNReal.ofReal (R^2*(1-s))*(∫⁻ _t in Ioo s 1,ENNReal.ofReal (2^dim)*smoothEnergy K u) := by
      apply mul_le_mul_left' _ _
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
      have ht0 : 0<t := lt_of_lt_of_le (by norm_num) (hs.trans ht.1.le)
      have hmap := dilation_restrict_volume_le K hc ht0 ht.2
      have hg : Measurable (fun x : Point dim => ENNReal.ofReal (gradientSq u x)) := ENNReal.measurable_ofReal.comp (gradient_sq_continuous hu).measurable
      change (∫⁻ z,ENNReal.ofReal (gradientSq u (dilation c t z)) ∂μ) ≤ _
      rw [←lintegral_map hg (dilation_continuous c t).measurable]
      calc
        _ ≤ ∫⁻ z,ENNReal.ofReal (gradientSq u z) ∂(ENNReal.ofReal (t^dim)⁻¹ • μ) :=
          lintegral_mono' hmap (fun _=>le_rfl)
        _ = ENNReal.ofReal (t^dim)⁻¹*smoothEnergy K u := by rw [lintegral_smul_measure];rfl
        _ ≤ _ := by
          gcongr
          rw [←inv_pow]
          apply pow_le_pow_left₀ (inv_nonneg.mpr ht0.le)
          exact (inv_le_iff_one_le_mul₀ ht0).2 (by linarith [hs.trans ht.1.le])
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]
      rw [show ENNReal.ofReal (R^2*(1-s))*(ENNReal.ofReal (2^dim)*smoothEnergy K u*ENNReal.ofReal (1-s)) =
        (ENNReal.ofReal (R^2*(1-s))*ENNReal.ofReal (2^dim)*ENNReal.ofReal (1-s))*smoothEnergy K u by ac_rfl,
        ←ENNReal.ofReal_mul (by positivity : 0≤R^2*(1-s)),←ENNReal.ofReal_mul (by positivity : 0≤R^2*(1-s)*2^dim)]
      congr 2
      ring

#print axioms smooth_dilation_L2gap
end RobinFull
