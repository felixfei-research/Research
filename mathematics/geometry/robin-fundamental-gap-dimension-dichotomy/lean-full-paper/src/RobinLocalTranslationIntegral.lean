import RobinLocalTranslationGap
import SteklovDilationGapIntegrated
noncomputable section
open Set Metric MeasureTheory Filter
open scoped ENNReal Pointwise Topology NNReal Interval
namespace RobinFull
variable {dim : ℕ}
set_option maxHeartbeats 3000000
theorem shift_dilation_restrict_le (K : Region dim) (c : (Point dim))
    {s : ℝ} (hs : 0<s) (hs1 : s<1) (t : (Point dim))
    (h : ∀ z∈K.carrier,dilation c s z-t∈K.carrier) :
    Measure.map (fun z=>dilation c s z-t) (BulkMeasure K.carrier) ≤
      ENNReal.ofReal (s^dim)⁻¹ • BulkMeasure K.carrier := by
  let T : (Point dim)→(Point dim):=fun z=>dilation c s z-t
  let D:=K.carrier
  have hm : Measurable T := ((dilation_continuous c s).sub continuous_const).measurable
  have hpre : D⊆T ⁻¹' D := h
  have he : T=dilation (c-(1-s)⁻¹ • t) s := by
    funext z
    unfold T dilation
    rw [smul_sub,smul_sub,smul_sub,smul_smul]
    have H : (1-s)⁻¹ - s*(1-s)⁻¹=1 := by field_simp [ne_of_gt (sub_pos.mpr hs1)]
    have H' : (1-s)⁻¹ • t-(s*(1-s)⁻¹) • t=t := by rw [←sub_smul,H,one_smul]
    have H'' : (s*(1-s)⁻¹) • t=(1-s)⁻¹ • t-t := by
      calc
        _ = (s*(1-s)⁻¹) • t+((1-s)⁻¹ • t-(s*(1-s)⁻¹) • t)-t := by rw [H']; abel
        _ = _ := by abel
    rw [H'']
    abel
  change Measure.map T (volume.restrict D) ≤ ENNReal.ofReal (s^dim)⁻¹ • volume.restrict D
  calc
    _ ≤ Measure.map T (volume.restrict (T ⁻¹' D)) :=
      Measure.map_mono (Measure.restrict_mono hpre le_rfl) hm
    _ = (Measure.map T volume).restrict D :=
      (Measure.restrict_map hm K.open_carrier.measurableSet).symm
    _ = _ := by rw [he,dilation_volume _ hs,Measure.restrict_smul]

theorem local_smooth_integrated_gap (K : Region dim) (c : (Point dim))
    {s ε : ℝ} (hs : 1/2≤s) (hs1 : s<1)
    (hMargin : ∀ z∈closure K.carrier,closedBall (dilation c s z) ε⊆K.carrier)
    {u : (Point dim)→ℝ} (hu : ContDiff ℝ 1 u) (t : (Point dim)) (ht : ‖t‖≤ε) :
    (∫⁻ z in K.carrier,ENNReal.ofReal ((u (dilation c s z)-u (dilation c s z-t))^2)) ≤
      ENNReal.ofReal (2^dim*‖t‖^2)*smoothEnergy K u := by
  let μ:=BulkMeasure K.carrier
  let ν:=(volume:Measure ℝ).restrict (Ioo 0 1)
  let F : (Point dim)×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal (gradientSq u (dilation c s p.1-p.2 • t))
  have hF : Measurable F := (show Measurable (fun x : Point dim => ENNReal.ofReal (gradientSq u x)) from ENNReal.measurable_ofReal.comp (gradient_sq_continuous hu).measurable).comp
    (((dilation_continuous c s).comp continuous_fst).sub (continuous_snd.smul continuous_const)).measurable
  have Hpt (z : (Point dim)) : ENNReal.ofReal ((u (dilation c s z)-u (dilation c s z-t))^2) ≤
      ENNReal.ofReal (‖t‖^2)*(∫⁻ a in Ioo 0 1,F (z,a)) := by
    have H:=ENNReal.ofReal_le_ofReal (local_smooth_point_gap hu (dilation c s z) t)
    have hC : Continuous (fun a : ℝ=>gradientSq u (dilation c s z-a • t)) :=
      (gradient_sq_continuous hu).comp (by fun_prop)
    rw [ENNReal.ofReal_mul (by positivity),SharpSteklov.steklov_interval_lintegral_nonneg (by norm_num) _ hC
      (fun a _=>gradient_sq_nonneg _ _)] at H
    exact H
  calc
    _ ≤ ∫⁻ z in K.carrier,ENNReal.ofReal (‖t‖^2)*(∫⁻ a in Ioo 0 1,F (z,a)) :=
      lintegral_mono Hpt
    _ = ENNReal.ofReal (‖t‖^2)*(∫⁻ a in Ioo 0 1,∫⁻ z in K.carrier,F (z,a)) := by
      rw [lintegral_const_mul _ (hF.lintegral_prod_right' (ν:=ν)),
        lintegral_lintegral (μ:=μ) (ν:=ν) (f:=fun z a=>F (z,a)) hF.aemeasurable,
        lintegral_prod_symm _ hF.aemeasurable]
    _ ≤ ENNReal.ofReal (‖t‖^2)*(∫⁻ _a in Ioo (0:ℝ) 1,ENNReal.ofReal (2^dim)*smoothEnergy K u) := by
      apply mul_le_mul_left' _ _
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with a ha
      have hs0 : 0<s:=by linarith
      have hInside (z : (Point dim)) (hz : z∈K.carrier) :
          dilation c s z-a • t∈K.carrier := by
        apply hMargin z (subset_closure hz)
        rw [mem_closedBall,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ha.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ha.2.le).trans ht
      have hmap:=shift_dilation_restrict_le K c hs0 hs1 (a • t) hInside
      change (∫⁻ z,ENNReal.ofReal (gradientSq u (dilation c s z-a • t)) ∂μ)≤_
      rw [←lintegral_map (show Measurable (fun x : Point dim => ENNReal.ofReal (gradientSq u x)) from ENNReal.measurable_ofReal.comp (gradient_sq_continuous hu).measurable)
        ((dilation_continuous c s).sub continuous_const).measurable]
      calc
        _ ≤ ∫⁻ z,ENNReal.ofReal (gradientSq u z) ∂(ENNReal.ofReal (s^dim)⁻¹ • μ):=lintegral_mono' hmap (fun _=>le_rfl)
        _ = ENNReal.ofReal (s^dim)⁻¹*smoothEnergy K u := by rw [lintegral_smul_measure];rfl
        _ ≤ _ := by
          gcongr
          rw [←inv_pow]
          apply pow_le_pow_left₀ (inv_nonneg.mpr hs0.le)
          exact (inv_le_iff_one_le_mul₀ hs0).2 (by linarith)
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Ioo]
      norm_num
      ac_rfl
#print axioms shift_dilation_restrict_le
#print axioms local_smooth_integrated_gap
end RobinFull
