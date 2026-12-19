import AABPoissonThresholdRunning
open MeasureTheory ProbabilityTheory Set Filter Finset OnlineTreeControl
open scoped ENNReal NNReal BigOperators Interval
noncomputable section
namespace AABFluid
open Classical
set_option maxHeartbeats 850000

theorem poisson_cheapest_adaptive_mark {p : ℝ} (hp : 0≤p) (f : ℝ→ℝ) (hf : Measurable f)
    (h0 : ∀ w,0≤f w) (h1 : ∀ w,f w≤1) :
    (∫ w in Ioc 0 p,f w)^2/2 ≤ ∫ w in Ioc 0 p,w*f w := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 p)
  let q := ∫ w,f w ∂μ
  haveI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hi : Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
    (ae_of_all _ (fun w => by simpa [Real.norm_eq_abs,abs_of_nonneg (h0 w)] using h1 w))
  have hq0 : 0≤q := integral_nonneg h0
  have hq1 : q≤p := (integral_mono hi (integrable_const 1) h1).trans_eq (by
    simp [μ,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal hp])
  let g := (Iic q).indicator (fun _ : ℝ => (1:ℝ))
  have hg : Integrable g μ := (integrable_const 1).indicator measurableSet_Iic
  have he : Iic q ∩ Ioc 0 p = Ioc 0 q := by
    ext t
    simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_Ioc]
    exact ⟨fun H => ⟨H.2.1,H.1⟩,fun H => ⟨H.2,H.1,H.2.trans hq1⟩⟩
  have hgm : (∫ w,g w ∂μ)=q := by
    unfold g μ
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,he]
    simp [Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal hq0]
  have hgg : (∫ w,w*g w ∂μ)=q^2/2 := by
    have hG (w : ℝ) : w*g w=(Iic q).indicator id w := by
      by_cases h : w≤q <;> simp [g,h]
    simp_rw [hG]
    unfold μ
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,he,
      ← intervalIntegral.integral_of_le hq0]
    change (∫ w in 0..q,w)=_
    rw [integral_id]
    ring
  have hs : ∀ᵐ w ∂μ, w∈Ioc 0 p := ae_restrict_mem measurableSet_Ioc
  have hfg (w : ℝ) : (w-q)*g w ≤ (w-q)*f w := by
    by_cases h : w≤q
    · simp only [g,Set.indicator_of_mem (Set.mem_Iic.mpr h)]
      exact mul_le_mul_of_nonpos_left (h1 w) (sub_nonpos.mpr h)
    · simp only [g,Set.indicator_of_notMem (fun hh => h (Set.mem_Iic.mp hh)),mul_zero]
      exact mul_nonneg (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h))) (h0 w)
  have hig : Integrable (fun w => w*g w) μ := by
    refine Integrable.of_bound ((measurable_id.mul (measurable_const.indicator measurableSet_Iic)).aestronglyMeasurable) p ?_
    filter_upwards [hs] with w hw
    by_cases h : w≤q
    · simp [g,h,Real.norm_eq_abs,abs_of_nonneg hw.1.le,hw.2]
    · simp [g,h,hp]
  have hif : Integrable (fun w => w*f w) μ := by
    refine Integrable.of_bound ((measurable_id.mul hf).aestronglyMeasurable) p ?_
    filter_upwards [hs] with w hw
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hw.1.le (h0 w))]
    exact (mul_le_mul_of_nonneg_left (h1 w) hw.1.le).trans (by simpa using hw.2)
  have hle : (∫ w,w*g w-q*g w ∂μ) ≤ ∫ w,w*f w-q*f w ∂μ := by
    apply integral_mono (hig.sub (hg.const_mul q)) (hif.sub (hi.const_mul q))
    intro w
    simpa only [sub_mul] using hfg w
  rw [integral_sub hig (hg.const_mul q),integral_sub hif (hi.const_mul q),integral_const_mul,
    integral_const_mul,hgm,hgg] at hle
  change q^2/2-q*q ≤ (∫ w,w*f w ∂μ)-q*q at hle
  exact (sub_le_sub_iff_right _).mp hle

#print axioms poisson_cheapest_adaptive_mark
end AABFluid
