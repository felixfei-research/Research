import SteklovLocalTranslationGap
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal Interval
namespace SharpSteklov
set_option maxHeartbeats 3000000
theorem steklov_shift_dilation_restrict_le (K : DiameterAlignedBody) (c : Plane)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) (t : Plane)
    (h : ∀ z∈interior K.carrier,steklovDilation c s z-t∈interior K.carrier) :
    Measure.map (fun z=>steklovDilation c s z-t) (steklovInteriorVolume K) ≤
      ENNReal.ofReal (s^2)⁻¹ • steklovInteriorVolume K := by
  let T : Plane→Plane:=fun z=>steklovDilation c s z-t
  let D:=interior K.carrier
  have hm : Measurable T := ((steklov_dilation_continuous c s).sub continuous_const).measurable
  have hpre : D⊆T ⁻¹' D := h
  have he : T=steklovDilation (c-(1-s)⁻¹ • t) s := by
    funext z
    unfold T steklovDilation
    rw [smul_sub,smul_sub,smul_sub,smul_smul]
    have H : (1-s)⁻¹ - s*(1-s)⁻¹=1 := by field_simp [ne_of_gt (sub_pos.mpr hs1)]
    have H' : (1-s)⁻¹ • t-(s*(1-s)⁻¹) • t=t := by rw [←sub_smul,H,one_smul]
    have H'' : (s*(1-s)⁻¹) • t=(1-s)⁻¹ • t-t := by
      calc
        _ = (s*(1-s)⁻¹) • t+((1-s)⁻¹ • t-(s*(1-s)⁻¹) • t)-t := by rw [H']; abel
        _ = _ := by abel
    rw [H'']
    abel
  change Measure.map T (volume.restrict D) ≤ ENNReal.ofReal (s^2)⁻¹ • volume.restrict D
  calc
    _ ≤ Measure.map T (volume.restrict (T ⁻¹' D)) :=
      Measure.map_mono (Measure.restrict_mono hpre le_rfl) hm
    _ = (Measure.map T volume).restrict D :=
      (Measure.restrict_map hm isOpen_interior.measurableSet).symm
    _ = _ := by rw [he,steklov_dilation_volume _ hs,Measure.restrict_smul]

theorem steklov_local_smooth_integrated_gap (K : DiameterAlignedBody) (c : Plane)
    {s ε : ℝ} (hs : 1/2≤s) (hs1 : s<1)
    (hMargin : ∀ z∈K.carrier,closedBall (steklovDilation c s z) ε⊆interior K.carrier)
    {u : Plane→ℝ} (hu : ContDiff ℝ 1 u) (t : Plane) (ht : ‖t‖≤ε) :
    (∫⁻ z in interior K.carrier,ENNReal.ofReal ((u (steklovDilation c s z)-u (steklovDilation c s z-t))^2)) ≤
      ENNReal.ofReal (8*‖t‖^2)*steklovSmoothEnergy K u := by
  let μ:=steklovInteriorVolume K
  let ν:=(volume:Measure ℝ).restrict (Ioo 0 1)
  let F : Plane×ℝ→ℝ≥0∞:=fun p=>steklovEnergyDensity u (steklovDilation c s p.1-p.2 • t)
  have hF : Measurable F := (steklov_energyDensity_measurable hu).comp
    (((steklov_dilation_continuous c s).comp continuous_fst).sub (continuous_snd.smul continuous_const)).measurable
  have Hpt (z : Plane) : ENNReal.ofReal ((u (steklovDilation c s z)-u (steklovDilation c s z-t))^2) ≤
      ENNReal.ofReal (2*‖t‖^2)*(∫⁻ a in Ioo 0 1,F (z,a)) := by
    have H:=ENNReal.ofReal_le_ofReal (steklov_local_smooth_point_gap hu (steklovDilation c s z) t)
    have hC : Continuous (fun a : ℝ=>steklovSmoothGradientSq u (steklovDilation c s z-a • t)) :=
      (steklov_smooth_gradient_continuous hu).comp (by fun_prop)
    rw [ENNReal.ofReal_mul (by positivity),steklov_interval_lintegral_nonneg (by norm_num) _ hC
      (fun a _=>steklov_smooth_gradient_nonneg _ _)] at H
    exact H
  calc
    _ ≤ ∫⁻ z in interior K.carrier,ENNReal.ofReal (2*‖t‖^2)*(∫⁻ a in Ioo 0 1,F (z,a)) :=
      lintegral_mono Hpt
    _ = ENNReal.ofReal (2*‖t‖^2)*(∫⁻ a in Ioo 0 1,∫⁻ z in interior K.carrier,F (z,a)) := by
      rw [lintegral_const_mul _ (hF.lintegral_prod_right' (ν:=ν)),
        lintegral_lintegral (μ:=μ) (ν:=ν) (f:=fun z a=>F (z,a)) hF.aemeasurable,
        lintegral_prod_symm _ hF.aemeasurable]
    _ ≤ ENNReal.ofReal (2*‖t‖^2)*(∫⁻ _a in Ioo (0:ℝ) 1,4*steklovSmoothEnergy K u) := by
      apply mul_le_mul_left' _ _
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with a ha
      have hs0 : 0<s:=by linarith
      have hInside (z : Plane) (hz : z∈interior K.carrier) :
          steklovDilation c s z-a • t∈interior K.carrier := by
        apply hMargin z (interior_subset hz)
        rw [mem_closedBall,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ha.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ha.2.le).trans ht
      have hmap:=steklov_shift_dilation_restrict_le K c hs0 hs1 (a • t) hInside
      change (∫⁻ z,steklovEnergyDensity u (steklovDilation c s z-a • t) ∂μ)≤_
      rw [←lintegral_map (steklov_energyDensity_measurable hu)
        ((steklov_dilation_continuous c s).sub continuous_const).measurable]
      calc
        _ ≤ ∫⁻ z,steklovEnergyDensity u z ∂(ENNReal.ofReal (s^2)⁻¹ • μ):=lintegral_mono' hmap (fun _=>le_rfl)
        _ = ENNReal.ofReal (s^2)⁻¹*steklovSmoothEnergy K u := by rw [lintegral_smul_measure];rfl
        _ ≤ _ := by
          gcongr
          rw [←show ENNReal.ofReal 4=(4:ℝ≥0∞) from by norm_num]
          apply ENNReal.ofReal_le_ofReal
          rw [inv_le_iff_one_le_mul₀ (sq_pos_of_pos hs0)]
          nlinarith
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]
      norm_num
      ring
#print axioms steklov_shift_dilation_restrict_le
#print axioms steklov_local_smooth_integrated_gap
end SharpSteklov
