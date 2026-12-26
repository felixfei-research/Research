import KleinGordonPrimitivePathFTC
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1500000

noncomputable def bankLogMajorant (r s : ℝ) : ℝ := Real.exp (-r*s)*(1+|Real.log s|)
noncomputable def bankLogIntegral (r x : ℝ) : ℝ := ∫ s in Ioc (0:ℝ) x,bankLogMajorant r s

theorem bankLogMajorant_integrable (r x : ℝ) (hr : 0≤r) (hx : 0≤x) :
    IntegrableOn (bankLogMajorant r) (Ioc 0 x) := by
  have hlog : IntervalIntegrable Real.log volume 0 x := intervalIntegrable_log'
  have hi : IntegrableOn (fun s:ℝ=>1+|Real.log s|) (Ioc 0 x) := by
    have h : IntervalIntegrable (fun s:ℝ=>1+|Real.log s|) volume 0 x :=
      (_root_.intervalIntegrable_const (c:=(1:ℝ))).add hlog.abs
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1 h
  apply hi.mono' 
  · have hc : ContinuousOn (bankLogMajorant r) (Ioc 0 x) := by
      intro s hs
      have hlogc := Real.continuousAt_log (ne_of_gt hs.1)
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul (continuousAt_const.add hlogc.abs)).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioc
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=x))] with s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (by unfold bankLogMajorant;positivity)]
  unfold bankLogMajorant
  exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hr hs.1.le]))

theorem bankLogIntegral_nonneg (r x : ℝ) : 0≤bankLogIntegral r x := by
  unfold bankLogIntegral bankLogMajorant
  exact integral_nonneg (fun _=>by positivity)

/-- The logarithmic remainder on a bank, after the Laplace weight,
vanishes in the large real-Laplace-parameter limit. Dominated
convergence uses the integrable true endpoint logarithm. -/
theorem bankLogIntegral_tendsto_zero (x : ℝ) (hx : 0≤x) :
    Tendsto (fun r:ℝ=>bankLogIntegral r x) atTop (nhds 0) := by
  let μ := volume.restrict (Ioc (0:ℝ) x)
  let H : ℝ→ℝ→ℝ := bankLogMajorant
  let g : ℝ→ℝ := fun s=>1+|Real.log s|
  have hint : Integrable g μ := by
    have hlog : IntervalIntegrable Real.log volume 0 x := intervalIntegrable_log'
    have h : IntervalIntegrable g volume 0 x := (_root_.intervalIntegrable_const (c:=(1:ℝ))).add hlog.abs
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).1 h
  have hm : ∀ᶠ r in atTop,AEStronglyMeasurable (H r) μ :=
    (eventually_ge_atTop (0:ℝ)).mono (fun r hr=>(bankLogMajorant_integrable r x hr hx).aestronglyMeasurable)
  have hb : ∀ᶠ r in atTop,∀ᵐ s ∂μ,‖H r s‖≤g s := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=x))] with s hs
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold H bankLogMajorant;positivity)]
    unfold H bankLogMajorant g
    exact mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hr hs.1.le]))
  have hlim : ∀ᵐ s ∂μ,Tendsto (fun r=>H r s) atTop (nhds ((fun _ : ℝ=>0) s)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=x))] with s hs
    have h : Tendsto (fun r:ℝ=> -r*s) atTop atBot := by
      have h0 : Tendsto (fun r:ℝ=>r*(-s)) atTop atBot := tendsto_id.atTop_mul_const_of_neg (by linarith [hs.1])
      exact h0.congr (fun r=>by ring)
    simpa only [H,bankLogMajorant,zero_mul] using (Real.tendsto_exp_atBot.comp h).mul_const (1+|Real.log s|)
  have hD := @tendsto_integral_filter_of_dominated_convergence ℝ ℝ _ _ _ μ ℝ atTop _ H (fun _=>0) g hm hb hint hlim
  simpa [bankLogIntegral,H,μ] using hD

end KGActual
#print axioms KGActual.bankLogIntegral_tendsto_zero
