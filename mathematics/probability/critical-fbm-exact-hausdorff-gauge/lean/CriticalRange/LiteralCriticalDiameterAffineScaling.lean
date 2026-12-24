import CriticalRange.LiteralCriticalGaugeRadialScaling
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Tactic.Abel

/-! Literal diameter-cover transport and exact degree-d scaling of
the critical range measure. The global extended gauge need not be
homogeneous: the logarithmic radial comparison is used only near
zero, followed by arbitrary positive scalar slack and the inverse
dilation. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology Pointwise

namespace CriticalRange
noncomputable section

/-- Transport of covers with an exact diameter multiplier. Only an
upper direction is needed here; the inverse will give equality for a
true dilation. -/
theorem actual_mkMetric_image_le_of_exact_diameter_scaling
    {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    (f : X → Y) (g : ℝ≥0∞ → ℝ≥0∞) (K : Set X) {q : ℝ≥0∞}
    (hq : q≠0) (hqTop : q≠∞)
    (hdiam : ∀ U : Set X, EMetric.diam (f '' U) = q * EMetric.diam U) :
    Measure.mkMetric g (f '' K) ≤ Measure.mkMetric (fun r => g (q*r)) K := by
  simp only [Measure.mkMetric_apply]
  refine iSup₂_le fun δ hδ => ?_
  have hs : 0 < δ/q := ENNReal.div_pos hδ.ne' hqTop
  have hscale : q*(δ/q) = δ := by
    calc
      _ = (q⁻¹*q)*δ := by
        rw [div_eq_mul_inv, mul_comm δ q⁻¹, ← mul_assoc, mul_comm q q⁻¹]
      _ = δ := by rw [ENNReal.inv_mul_cancel hq hqTop,one_mul]
  refine le_trans ?_ (le_iSup₂_of_le (δ/q) hs le_rfl)
  refine le_iInf fun U => le_iInf fun hU => le_iInf fun hD => ?_
  have hc : f '' K ⊆ ⋃ n, f '' U n := by
    rw [← image_iUnion]
    exact image_mono hU
  have hd (n : ℕ) : EMetric.diam (f '' U n) ≤ δ := by
    rw [hdiam]
    exact (mul_le_mul_left' (hD n) q).trans_eq hscale
  refine iInf₂_le_of_le (fun n => f '' U n) hc (iInf_le_of_le hd ?_)
  refine ENNReal.tsum_le_tsum fun n => iSup_le fun hn => ?_
  exact le_iSup_of_le (image_nonempty.mp hn) (by rw [hdiam])

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [MeasurableSpace X] [BorelSpace X]

private theorem literal_diameter_measure_smul_le_with_slack (d : ℕ) (K : Set X)
    {a e : ℝ} (ha : 0<a) (he : 0<e) :
    criticalDiameterMeasure d (a • K) ≤
      ENNReal.ofReal (a^d*(1+e)^2) * criticalDiameterMeasure d K := by
  let q : ℝ≥0∞ := ENNReal.ofReal a
  let c : ℝ≥0∞ := ENNReal.ofReal (a^d*(1+e)^2)
  have hq : q≠0 := (ENNReal.ofReal_pos.mpr ha).ne'
  have hqTop : q≠∞ := ENNReal.ofReal_ne_top
  have hcReal : 0 < a^d*(1+e)^2 := by positivity
  have hc : c≠0 := (ENNReal.ofReal_pos.mpr hcReal).ne'
  have hcTop : c≠∞ := ENNReal.ofReal_ne_top
  have hD (U : Set X) : EMetric.diam ((fun z : X => a • z) '' U) = q*EMetric.diam U := by
    change EMetric.diam (a • U) = q*EMetric.diam U
    have hn : (↑‖a‖₊ : ℝ≥0∞) = q := by
      change ‖a‖ₑ = ENNReal.ofReal a
      exact Real.enorm_of_nonneg ha.le
    rw [ediam_smul₀, ENNReal.smul_def, smul_eq_mul, hn]
  have hCover := actual_mkMetric_image_le_of_exact_diameter_scaling
    (fun z : X => a • z) (criticalDiameterGauge d) K hq hqTop hD
  have hNear : (fun r : ℝ≥0∞ => criticalDiameterGauge d (q*r)) ≤ᶠ[𝓝[≥] 0]
      c • criticalDiameterGauge d := by
    simpa only [q,c,Pi.smul_apply,smul_eq_mul] using
      (literal_critical_gauge_eventually_dilation_le d ha he)
  have hM : (Measure.mkMetric (fun r => criticalDiameterGauge d (q*r)) : Measure X) ≤
      c • criticalDiameterMeasure d :=
    Measure.mkMetric_mono_smul hcTop hc hNear
  have hAt := (Measure.le_iff'.mp hM) K
  rw [Measure.smul_apply,smul_eq_mul] at hAt
  exact hCover.trans hAt

theorem literal_critical_diameter_measure_smul_le (d : ℕ) (K : Set X)
    {a : ℝ} (ha : 0<a) :
    criticalDiameterMeasure d (a • K) ≤ ENNReal.ofReal (a^d) * criticalDiameterMeasure d K := by
  by_cases hf : criticalDiameterMeasure d K = ∞
  · rw [hf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (pow_pos ha d)).ne']
    exact le_top
  · haveI : NeBot (𝓝[>] (0:ℝ)) := nhdsGT_neBot_of_exists_gt ⟨1,by norm_num⟩
    have hcont : Continuous (fun e : ℝ => ENNReal.ofReal (a^d*(1+e)^2)) :=
      ENNReal.continuous_ofReal.comp
        (continuous_const.mul ((continuous_const.add continuous_id).pow 2))
    have hlim : Tendsto (fun e : ℝ => ENNReal.ofReal (a^d*(1+e)^2)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (a^d))) :=
      (hcont.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto (ENNReal.Tendsto.mul_const hlim (Or.inr hf)) ?_
    have hEventually : ∀ᶠ e : ℝ in 𝓝[>] 0, 0<e := self_mem_nhdsWithin
    filter_upwards [hEventually] with e he
    exact literal_diameter_measure_smul_le_with_slack d K ha he

/-- The exact, not just up-to-constant, critical diameter scaling law. -/
theorem literal_critical_diameter_measure_smul (d : ℕ) (K : Set X)
    {a : ℝ} (ha : 0<a) :
    criticalDiameterMeasure d (a • K) = ENNReal.ofReal (a^d) * criticalDiameterMeasure d K := by
  apply le_antisymm (literal_critical_diameter_measure_smul_le d K ha)
  have hInv : ENNReal.ofReal ((a⁻¹:ℝ)^d) = (ENNReal.ofReal (a^d))⁻¹ := by
    rw [inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos ha d)]
  have hBack := literal_critical_diameter_measure_smul_le d (a • K) (inv_pos.mpr ha)
  rw [smul_smul, inv_mul_cancel₀ ha.ne', one_smul, hInv] at hBack
  have hn := (ENNReal.ofReal_pos.mpr (pow_pos ha d)).ne'
  calc
    _ ≤ ENNReal.ofReal (a^d) * ((ENNReal.ofReal (a^d))⁻¹ *
        criticalDiameterMeasure d (a • K)) := mul_le_mul_left' hBack _
    _ = _ := by rw [← mul_assoc, ENNReal.mul_inv_cancel hn ENNReal.ofReal_ne_top, one_mul]

section Translation

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]

private theorem literal_critical_diameter_measure_translate_le (d : ℕ) (K : Set E) (b : E) :
    criticalDiameterMeasure d ((fun z => b+z) '' K) ≤ criticalDiameterMeasure d K := by
  have hD (U : Set E) : EMetric.diam ((fun z => b+z) '' U) =
      (1:ℝ≥0∞)*EMetric.diam U := by
    rw [one_mul]
    exact (isometry_add_left b).ediam_image U
  simpa only [criticalDiameterMeasure,one_mul] using
    (actual_mkMetric_image_le_of_exact_diameter_scaling
      (fun z => b+z) (criticalDiameterGauge d) K (by norm_num) (by norm_num) hD)

theorem literal_critical_diameter_measure_translate (d : ℕ) (K : Set E) (b : E) :
    criticalDiameterMeasure d ((fun z => b+z) '' K) = criticalDiameterMeasure d K := by
  apply le_antisymm (literal_critical_diameter_measure_translate_le d K b)
  have hBack := literal_critical_diameter_measure_translate_le d ((fun z => b+z) '' K) (-b)
  have hInv : (fun z : E => -b+(b+z)) = id := by
    funext z
    change -b+(b+z) = z
    abel
  rw [image_image,hInv,image_id] at hBack
  exact hBack

end Translation

/-- Exact affine rescaling in the spatial range, not a statement about
the stochastic invariance of the process law. -/
theorem literal_critical_diameter_measure_affine (d : ℕ) (K : Set X)
    {a : ℝ} (ha : 0<a) (b : X) :
    criticalDiameterMeasure d ((fun z : X => b+a • z) '' K) =
      ENNReal.ofReal (a^d)*criticalDiameterMeasure d K := by
  have hImage : ((fun z : X => b+a • z) '' K) = ((fun z : X => b+z) '' (a • K)) := by
    change ((fun z : X => b+a • z) '' K) =
      ((fun z : X => b+z) '' ((fun z : X => a • z) '' K))
    rw [image_image]
  rw [hImage, literal_critical_diameter_measure_translate,
    literal_critical_diameter_measure_smul d K ha]

end
end CriticalRange
