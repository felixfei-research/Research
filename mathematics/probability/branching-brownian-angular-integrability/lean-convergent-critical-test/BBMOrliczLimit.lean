import BBMTimeIntegral
open Set MeasureTheory Filter
open scoped ENNReal
namespace BBMConvergent
theorem actual_critical_mixture_integrable {A : Type*} [MeasurableSpace A] (m : Measure A) [SFinite m]
    {L g : ℝ→ℝ} (hL : Measurable L) (hg : Measurable g) {d p : ℝ} {Y : A→ℝ} (hY : Measurable Y)
    {B₀ B₁ : ℝ≥0∞} (h0 : B₀≠⊤) (h1 : B₁≠⊤)
    (hK : laplaceKernel L d 0 ≠ ⊤)
    (hJ : (∫⁻ s in Ioi 1, exponentWeight g (p-1) s*laplaceKernel L d (g s)) ≠ ⊤)
    (hM : ∀ δ∈Ioc 0 d, (∫⁻ y, ENNReal.ofReal (Y y^(p-δ)) ∂m) ≤ B₀ + B₁*
        (∫⁻ s in Ioi 1,exponentWeight g (p-1-δ) s)) :
    (∫⁻ y,mix L d p (Y y) ∂m)≠⊤ := by
  rw [actual_tonelli_mix m hL hY]
  let w := fun δ => ENNReal.ofReal (mixtureWeight L δ)
  let J := fun δ => ∫⁻ s in Ioi 1,exponentWeight g (p-1-δ) s
  have hw : Measurable w := by unfold w mixtureWeight; fun_prop
  have hle : (∫⁻ δ in Ioc 0 d, w δ*(∫⁻ y,ENNReal.ofReal (Y y^(p-δ)) ∂m)) ≤
      ∫⁻ δ in Ioc 0 d, B₀*w δ + B₁*(w δ*J δ) := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc 0 d) measurableSet_Ioc] with δ hδ
    convert mul_le_mul_left' (hM δ hδ) (w δ) using 1
    rw [mul_add]
    ac_rfl
  refine ne_top_of_le_ne_top ?_ hle
  rw [lintegral_add_left (measurable_const.mul hw), lintegral_const_mul' _ _ h0, lintegral_const_mul' _ _ h1]
  have hK0 : (∫⁻ δ in Ioc 0 d, w δ)=laplaceKernel L d 0 := by simp [w,laplaceKernel]
  rw [hK0]
  change B₀*laplaceKernel L d 0 + B₁*(∫⁻ δ in Ioc 0 d,ENNReal.ofReal (mixtureWeight L δ)*
    (∫⁻ s in Ioi 1,exponentWeight g (p-1-δ) s))≠⊤
  rw [actual_tonelli_time hL hg]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top h0 hK,ENNReal.mul_ne_top h1 hJ⟩

theorem actual_critical_orlicz_integrable {A : Type*} [MeasurableSpace A] (m : Measure A) [IsFiniteMeasure m]
    {L : ℝ→ℝ} {Y : A→ℝ} {X b P d p R : ℝ}
    (H : PotterControl L X b P) (hd : 0<d) (hdX : d*X≤1) (hR : 0<R)
    (hXR : X≤Real.log R) (hR₂ : 2≤d*Real.log R)
    (hmono : ∀ u≥X, ∀ v≥u, L u≤L v)
    (hY : ∀ᵐ y ∂m, 0≤Y y) {B : ℝ≥0∞} (hB : B≠⊤)
    (hsmall : ∀ x∈Icc 0 R, criticalCost L p x≤B)
    (hMix : (∫⁻ y,mix L d p (Y y) ∂m)≠⊤) :
    (∫⁻ y,criticalCost L p (Y y) ∂m)≠⊤ := by
  let c := ENNReal.ofReal (Real.exp (-2)/(2*P))
  have hc0 : c≠0 := ne_of_gt (ENNReal.ofReal_pos.2 (div_pos (Real.exp_pos _)
    (mul_pos (by norm_num) (zero_lt_one.trans_le H.constant))))
  have hci : c⁻¹≠⊤ := ENNReal.inv_ne_top.2 hc0
  have hh : ∀ᵐ y ∂m, criticalCost L p (Y y)≤B+c⁻¹*mix L d p (Y y) := by
    filter_upwards [hY] with y hy
    by_cases hyR : Y y≤R
    · exact (hsmall _ ⟨hy,hyR⟩).trans le_self_add
    · have hyR' := (lt_of_not_ge hyR).le
      have hlog := Real.log_le_log hR hyR'
      have h := cost_at_large_x (p:=p) H hd hdX (hR.trans_le hyR') (hXR.trans hlog)
        (hR₂.trans (mul_le_mul_of_nonneg_left hlog hd.le)) hmono
      apply le_trans ?_ (le_add_of_nonneg_left (zero_le B))
      calc
        _ = c⁻¹*(c*criticalCost L p (Y y)) := by
          rw [← mul_assoc,ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top,one_mul]
        _ ≤ _ := mul_le_mul_left' h _
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae hh)
  rw [lintegral_add_left measurable_const,lintegral_const,lintegral_const_mul' _ _ hci]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hB (measure_ne_top _ _),ENNReal.mul_ne_top hci hMix⟩

end BBMConvergent
