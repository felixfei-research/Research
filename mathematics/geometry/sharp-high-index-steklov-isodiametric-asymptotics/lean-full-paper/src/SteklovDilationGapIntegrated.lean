import SteklovDilationSmoothGap

noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal Interval
namespace SharpSteklov

theorem steklov_interval_lintegral_nonneg {a b : ℝ} (hab : a≤b)
    (f : ℝ→ℝ) (hf : Continuous f) (hn : ∀ x∈Icc a b,0≤f x) :
    ENNReal.ofReal (∫ x in a..b,f x)=∫⁻ x in Ioo a b,ENNReal.ofReal (f x) := by
  rw [intervalIntegral.integral_of_le hab,ofReal_integral_eq_lintegral_ofReal (hf.intervalIntegrable a b).1]
  · rw [Measure.restrict_congr_set ((Ioc_ae_eq_Icc (μ:=volume)).trans (Ioo_ae_eq_Icc (μ:=volume)).symm)]
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    exact hn x ⟨hx.1.le,hx.2⟩

theorem steklov_smooth_dilation_L2gap (K : DiameterAlignedBody) {c : Plane}
    (hc : c∈interior K.carrier) {u : Plane→ℝ} (hu : ContDiff ℝ 1 u)
    {s : ℝ} (hs : 1/2≤s) (hs1 : s<1) :
    (∫⁻ z in interior K.carrier,ENNReal.ofReal ((u z-u (steklovDilation c s z))^2))≤
      ENNReal.ofReal (8*(1-s)^2)*steklovSmoothEnergy K u := by
  let μ:=steklovInteriorVolume K
  let ν:=(volume:Measure ℝ).restrict (Ioo s 1)
  let F : Plane×ℝ→ℝ≥0∞ := fun p=>steklovEnergyDensity u (steklovDilation c p.2 p.1)
  have hF : Measurable F := by
    apply (steklov_energyDensity_measurable hu).comp
    unfold steklovDilation
    fun_prop
  have Hpt (z : Plane) (hz : z∈interior K.carrier) :
      ENNReal.ofReal ((u z-u (steklovDilation c s z))^2)≤
        ENNReal.ofReal (2*(1-s))*(∫⁻ t in Ioo s 1,F (z,t)) := by
    have H:=ENNReal.ofReal_le_ofReal (steklov_dilation_smooth_point_gap K (interior_subset hc) (interior_subset hz) hu hs1)
    have hC : Continuous (fun t=>steklovSmoothGradientSq u (steklovDilation c t z)) :=
      (steklov_smooth_gradient_continuous hu).comp (by unfold steklovDilation;fun_prop)
    rw [ENNReal.ofReal_mul (by linarith : 0≤2*(1-s)),
      steklov_interval_lintegral_nonneg hs1.le _ hC (fun t _=>steklov_smooth_gradient_nonneg _ _)] at H
    exact H
  calc
    _ ≤ ∫⁻ z in interior K.carrier,ENNReal.ofReal (2*(1-s))*(∫⁻ t in Ioo s 1,F (z,t)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) isOpen_interior.measurableSet] with z hz
      exact Hpt z hz
    _ = ENNReal.ofReal (2*(1-s))*(∫⁻ t in Ioo s 1, ∫⁻ z in interior K.carrier,F (z,t)) := by
      rw [lintegral_const_mul _ (hF.lintegral_prod_right' (ν:=ν)),
        lintegral_lintegral (μ:=μ) (ν:=ν) (f:=fun z t=>F (z,t)) hF.aemeasurable,
        lintegral_prod_symm _ hF.aemeasurable]
    _ ≤ ENNReal.ofReal (2*(1-s))*(∫⁻ _t in Ioo s 1,4*steklovSmoothEnergy K u) := by
      apply mul_le_mul_left' _ _
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
      have ht0 : 0<t := lt_of_lt_of_le (by norm_num) (hs.trans ht.1.le)
      have hmap:=steklov_dilation_restrict_volume_le K hc ht0 ht.2
      have hg:=steklov_energyDensity_measurable hu
      change (∫⁻ z,steklovEnergyDensity u (steklovDilation c t z) ∂μ)≤_
      rw [←lintegral_map hg (steklov_dilation_continuous c t).measurable]
      calc
        _ ≤ ∫⁻ z,steklovEnergyDensity u z ∂(ENNReal.ofReal (t^2)⁻¹ • μ):=lintegral_mono' hmap (fun _=>le_rfl)
        _ = ENNReal.ofReal (t^2)⁻¹*steklovSmoothEnergy K u := by rw [lintegral_smul_measure];rfl
        _ ≤ _ := by
          gcongr
          rw [←show ENNReal.ofReal 4=(4:ℝ≥0∞) from by norm_num]
          apply ENNReal.ofReal_le_ofReal
          rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos ht0)]
          have Ht : (1/2:ℝ)≤t := hs.trans ht.1.le
          nlinarith
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo,
        show (4:ℝ≥0∞)=ENNReal.ofReal 4 from by norm_num]
      rw [show ENNReal.ofReal (2*(1-s))*(ENNReal.ofReal 4*steklovSmoothEnergy K u*ENNReal.ofReal (1-s)) =
        (ENNReal.ofReal (2*(1-s))*ENNReal.ofReal 4*ENNReal.ofReal (1-s))*steklovSmoothEnergy K u by ac_rfl,
        ←ENNReal.ofReal_mul (by linarith : 0≤2*(1-s)),←ENNReal.ofReal_mul (by linarith : 0≤2*(1-s)*4)]
      congr 2
      ring

#print axioms steklov_smooth_dilation_L2gap
end SharpSteklov
