import CriticalRange.LiteralGaugeAnalysis

/-! Real logarithmic comparison at a fixed positive spatial dilation.
The constant tends to the exact degree-d dilation factor. This is a
direct analytic argument, with no black-box slow variation hypothesis. -/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace CriticalRange
noncomputable section

theorem literal_critical_real_gauge_eventually_dilation_le
    (d : ℕ) {a e : ℝ} (ha : 0<a) (he : 0<e) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      criticalGaugeReal d (a*r) ≤ (a^d*(1+e)^2)*criticalGaugeReal d r := by
  let L : ℝ → ℝ := fun r => Real.log (1/r)
  let T : ℝ → ℝ := fun r => Real.log (Real.log (L r))
  let C : ℝ := |Real.log a|
  have hC₀ : 0≤C := abs_nonneg _
  have hLtop : Tendsto L (𝓝[>] (0:ℝ)) atTop := by
    simpa only [L, one_div,Real.log_inv,Function.comp_def] using
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  have hLLtop := Real.tendsto_log_atTop.comp hLtop
  have hTtop : Tendsto T (𝓝[>] (0:ℝ)) atTop := Real.tendsto_log_atTop.comp hLLtop
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
  have hLarge : ∀ᶠ r : ℝ in 𝓝[>] 0, Real.exp 1+C+2<L r :=
    hLtop.eventually (eventually_gt_atTop _)
  have hLin : ∀ᶠ r : ℝ in 𝓝[>] 0, C/e<L r :=
    hLtop.eventually (eventually_gt_atTop _)
  have hLogLin : ∀ᶠ r : ℝ in 𝓝[>] 0, Real.log 2/e<T r :=
    hTtop.eventually (eventually_gt_atTop _)
  filter_upwards [hp,hLarge,hLin,hLogLin] with r hr hBig hCE hTE
  have hShift : L (a*r) = L r-Real.log a := by
    simp only [L,one_div,Real.log_inv,Real.log_mul ha.ne' hr.ne']
    ring
  have hAbs₁ : Real.log a≤C := le_abs_self _
  have hAbs₂ : -Real.log a≤C := neg_le_abs _
  have hExp₀ := Real.exp_pos (1:ℝ)
  have hL₂ : 2<L r := by linarith only [hBig,hC₀,hExp₀]
  have hLr₀ : 0<L r := by linarith only [hL₂]
  have hLaExp : Real.exp 1<L (a*r) := by
    rw [hShift]
    linarith only [hBig,hAbs₁]
  have hLa₀ : 0<L (a*r) := hExp₀.trans hLaExp
  have hLogLa : 1<Real.log (L (a*r)) := by
    have hh := Real.log_lt_log hExp₀ hLaExp
    rwa [Real.log_exp] at hh
  have hTa₀ : 0<T (a*r) := Real.log_pos hLogLa
  have hCmul : C≤L r*e := (div_le_iff₀ he).1 hCE.le
  have hLE : L (a*r)≤(1+e)*L r := by
    rw [hShift]
    nlinarith only [hCmul,hAbs₂]
  have hLdouble : L (a*r)≤2*L r := by
    rw [hShift]
    linarith only [hBig,hAbs₂,hExp₀]
  have hLrLog₀ : 0<Real.log (L r) := Real.log_pos (by linarith only [hL₂])
  have hLogDouble : Real.log (L (a*r))≤2*Real.log (L r) := by
    calc
      _ ≤ Real.log (2*L r) := Real.log_le_log hLa₀ hLdouble
      _ = Real.log 2+Real.log (L r) := Real.log_mul (by norm_num) hLr₀.ne'
      _ ≤ _ := by linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) hL₂.le]
  have hTplus : T (a*r)≤Real.log 2+T r := by
    calc
      _ ≤ Real.log (2*Real.log (L r)) :=
        Real.log_le_log (zero_lt_one.trans hLogLa) hLogDouble
      _ = _ := Real.log_mul (by norm_num) hLrLog₀.ne'
  have hTmul : Real.log (2:ℝ)≤T r*e := (div_le_iff₀ he).1 hTE.le
  have hT : T (a*r)≤(1+e)*T r := by nlinarith only [hTplus,hTmul]
  have hLT := mul_le_mul hLE hT hTa₀.le (by positivity : 0≤(1+e)*L r)
  change (a*r)^d*L (a*r)*T (a*r) ≤ (a^d*(1+e)^2)*(r^d*L r*T r)
  rw [mul_pow]
  calc
    _ = (a^d*r^d)*(L (a*r)*T (a*r)) := by ring
    _ ≤ (a^d*r^d)*(((1+e)*L r)*((1+e)*T r)) :=
      mul_le_mul_of_nonneg_left hLT (by positivity)
    _ = _ := by ring

theorem literal_critical_gauge_eventually_dilation_le
    (d : ℕ) {a e : ℝ} (ha : 0<a) (he : 0<e) :
    ∀ᶠ r : ℝ≥0∞ in 𝓝[≥] 0,
      criticalDiameterGauge d (ENNReal.ofReal a*r) ≤
        ENNReal.ofReal (a^d*(1+e)^2)*criticalDiameterGauge d r := by
  have hAt : ContinuousAt ENNReal.toReal (0:ℝ≥0∞) := ENNReal.continuousAt_toReal (by simp)
  have hTo : Tendsto ENNReal.toReal (𝓝[>] (0:ℝ≥0∞)) (𝓝 (0:ℝ)) := by
    simpa only [ENNReal.toReal_zero] using hAt.tendsto.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ r : ℝ≥0∞ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
  have hFinite : ∀ᶠ r : ℝ≥0∞ in 𝓝[>] 0, r<∞ :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ≥0∞)<∞ by simp))
  have hToRight : Tendsto ENNReal.toReal (𝓝[>] (0:ℝ≥0∞)) (𝓝[>] (0:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hTo,?_⟩
    filter_upwards [hPos,hFinite] with r hr ht
    exact ENNReal.toReal_pos hr.ne' ht.ne
  have hEv := hToRight.eventually (literal_critical_real_gauge_eventually_dilation_le d ha he)
  have hRight : ∀ᶠ r : ℝ≥0∞ in 𝓝[>] 0,
      criticalDiameterGauge d (ENNReal.ofReal a*r) ≤
        ENNReal.ofReal (a^d*(1+e)^2)*criticalDiameterGauge d r := by
    filter_upwards [hEv] with r hr
    unfold criticalDiameterGauge
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha.le]
    have hCoef : 0 ≤ a^d*(1+e)^2 := by positivity
    simpa only [ENNReal.ofReal_mul hCoef] using (ENNReal.ofReal_le_ofReal hr)
  rw [← Ioi_insert,nhdsWithin_insert,Filter.eventually_sup]
  exact ⟨by simp,hRight⟩

end
end CriticalRange
