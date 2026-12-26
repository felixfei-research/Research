import KleinGordonTrueRealSourceBound

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 200000

/-- Continuous short-lag kernel integral extends to a real left endpoint
when the field's inverse loss and the kernel zero give one integrable
majorant. The moving upper integration limit is included. -/
theorem realLeftVolterraIntegral_limit (f K : ℝ→Wiener) (a μ A M : ℝ)
    (ha : 0≤a) (haμ : a<μ) (hA : 0≤A) (hM : 0≤M)
    (hcont : ContinuousOn f (Ico 0 μ)) (hKc : Continuous K)
    (hK : ∀ w∈Icc 0 μ,‖K w‖≤w*A)
    (hfM : ∀ s∈Ioo a μ,‖f s‖≤3/(μ-s)*M) :
    Tendsto (fun t=>∫ s in a..t,wienerConvolution (f s) (K (t-s)))
      (nhdsWithin μ (Iio μ)) (nhds (∫ s in Ioo a μ,wienerConvolution (f s) (K (μ-s)))) := by
  let ν := volume.restrict (Ioo a μ)
  let F : ℝ→ℝ→Wiener := fun t => (Ioc a t).indicator (fun s=>wienerConvolution (f s) (K (t-s)))
  let P : ℝ→Wiener := fun s=>wienerConvolution (f s) (K (μ-s))
  let l := nhdsWithin μ (Iio μ)
  letI : l.IsCountablyGenerated := by dsimp [l]; infer_instance
  have ht : Tendsto (fun t:ℝ=>t) l (nhds μ) := nhdsWithin_le_nhds
  have haev : ∀ᶠ t in l,a<t ∧ t<μ := (ht.eventually (isOpen_Ioi.mem_nhds haμ)).and self_mem_nhdsWithin
  have hFmeas : ∀ᶠ t in l,AEStronglyMeasurable (F t) ν := by
    filter_upwards [haev] with t ht
    have hh : ContinuousOn (fun s=>wienerConvolution (f s) (K (t-s))) (Ioc a t) := by
      have hfc' : ContinuousOn f (Ioc a t) := hcont.mono (fun s hs=>⟨ha.trans hs.1.le,hs.2.trans_lt ht.2⟩)
      have hKs : ContinuousOn (fun s : ℝ=>K (t-s)) (Ioc a t) := (hKc.comp (continuous_const.sub continuous_id)).continuousOn
      exact (wienerConvolutionCLM.continuous.comp_continuousOn hfc').clm_apply hKs
    change AEStronglyMeasurable ((Ioc a t).indicator (fun s=>wienerConvolution (f s) (K (t-s)))) ν
    exact ((aestronglyMeasurable_indicator_iff measurableSet_Ioc).2 (hh.aestronglyMeasurable measurableSet_Ioc)).mono_measure Measure.restrict_le_self
  have hbound : ∀ᶠ t in l,∀ᵐ s ∂ν,‖F t s‖≤3*A*M := by
    filter_upwards [haev] with t ht
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=a) (b:=μ))] with s hs
    by_cases hm : s∈Ioc a t
    · rw [show F t s=wienerConvolution (f s) (K (t-s)) from indicator_of_mem hm _]
      have hμs : 0<μ-s := sub_pos.mpr hs.2
      have hfM' := hfM s hs
      have hw : t-s∈Icc 0 μ := ⟨sub_nonneg.mpr hm.2,by linarith [ha,hs.1,ht.2]⟩
      calc
        _ ≤ ‖f s‖*‖K (t-s)‖ := wienerConvolution_norm_le _ _
        _ ≤ (3/(μ-s)*M)*((t-s)*A) := mul_le_mul hfM' (hK _ hw) (norm_nonneg _) (by positivity)
        _ = (3*A*M)*((t-s)/(μ-s)) := by ring
        _ ≤ 3*A*M := by
          have hh : (t-s)/(μ-s)≤1 := (div_le_one hμs).2 (by linarith [ht.2])
          simpa using mul_le_mul_of_nonneg_left hh (show 0≤3*A*M by positivity)
    · rw [show F t s=0 from indicator_of_notMem hm _,norm_zero]; positivity
  have hlim : ∀ᵐ s ∂ν,Tendsto (fun t=>F t s) l (nhds (P s)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=a) (b:=μ))] with s hs
    have hcont' : ContinuousAt (fun t=>wienerConvolution (f s) (K (t-s))) μ :=
      (wienerConvolutionCLM (f s)).continuous.continuousAt.comp (hKc.continuousAt.comp (continuousAt_id.sub continuousAt_const))
    have hev : (fun t=>wienerConvolution (f s) (K (t-s))) =ᶠ[l] (fun t=>F t s) := by
      filter_upwards [ht.eventually (isOpen_Ioi.mem_nhds hs.2)] with t hts
      change wienerConvolution (f s) (K (t-s))=(Ioc a t).indicator (fun u=>wienerConvolution (f u) (K (t-u))) s
      exact (indicator_of_mem (show s∈Ioc a t from ⟨hs.1,hts.le⟩) (fun u=>wienerConvolution (f u) (K (t-u)))).symm
    exact Filter.Tendsto.congr' hev (hcont'.tendsto.mono_left nhdsWithin_le_nhds)
  have hI : Integrable (fun _ : ℝ=>3*A*M) ν := by
    letI : IsFiniteMeasure ν := ⟨by dsimp [ν];rw [Measure.restrict_apply_univ];exact measure_Ioo_lt_top⟩
    exact integrable_const (3*A*M)
  have hDCT : Tendsto (fun t : ℝ=>∫ s,F t s ∂ν) l (nhds (∫ s,P s ∂ν)) :=
    @tendsto_integral_filter_of_dominated_convergence ℝ Wiener _ _ _ ν ℝ l _ F P (fun _=>3*A*M) hFmeas hbound hI hlim
  apply Filter.Tendsto.congr' _ hDCT
  filter_upwards [haev] with t ht
  change (∫ s,F t s ∂ν)=∫ s in a..t,wienerConvolution (f s) (K (t-s))
  rw [show F t=(Ioc a t).indicator (fun s=>wienerConvolution (f s) (K (t-s))) from rfl,
    MeasureTheory.integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le ht.1.le]
  have hmeas : ν.restrict (Ioc a t)=volume.restrict (Ioc a t) := by
    dsimp [ν]
    rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr]
    exact fun s hs=>⟨hs.1,hs.2.trans_lt ht.2⟩
  change (∫ s,wienerConvolution (f s) (K (t-s)) ∂(ν.restrict (Ioc a t)))=_
  rw [hmeas]

/-- The actual complete nonlinear Wiener source has a finite norm limit
at the first positive resonance approached along the real interval from the
left. This uses dominated convergence of the exact nonlinear history split:
the simple inverse loss is cancelled by the genuine kernel's linear zero. -/
theorem actual_first_resonance_real_left_source_limit (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) :
    ∃ Gμ : Wiener,Tendsto (rayNonlinear (shiftedOddCoefficient c)
      (actualRealBorelRay c C q hc3 hC hq hc)) (nhdsWithin firstOddResonance (Iio firstOddResonance)) (nhds Gμ) := by
  let μ := firstOddResonance
  let f := actualRealBorelRay c C q hc3 hC hq hc
  let d := shiftedOddCoefficient c
  let G := rayNonlinear d f
  obtain ⟨a0,ha0min,ha0μ,M,hM,hG0M⟩ := actual_first_resonance_real_left_source_bounded c C q hc3 hC hq hc
  let a := max a0 (μ/2)
  have ha : 1≤a := ha0min.trans (le_max_left _ _)
  have haμ : a<μ := max_lt ha0μ (by linarith [firstOddResonance_range.1])
  have ha2 : μ≤2*a := by have h := le_max_right a0 (μ/2);linarith
  have hGM : ∀ t∈Ico a μ, ‖G t‖≤M := fun t ht=>hG0M t ⟨(le_max_left _ _).trans ht.1,ht.2⟩
  have ha0 : 0≤a := by linarith
  let g := rayHistory f a
  have hfc := actualRealBorelRay_causal c C q hc3 hC hq hc
  have hgc := rayHistory_causal f hfc a
  have hcont := actualRealBorelRay_continuous c C q hc3 hC hq hc
  have hg : BoundedIntegrable g := actual_real_history_bounded c C q hc3 hC hq hc a ha0 haμ
  obtain ⟨hi,B,hB,hgB⟩ := hg
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let Q := max L (max B μ)
  have hQ : 1≤Q := hL.trans (le_max_left _ _)
  have hBQ : B≤Q := (le_max_left _ _).trans (le_max_right _ _)
  have hμQ : μ≤Q := (le_max_right _ _).trans (le_max_right _ _)
  have hLQ : L≤Q := le_max_left _ _
  have hdQ : ∀ n,‖d n‖≤Q^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
  let K := rayDerivativeKernel d g
  let A := ∑' n,rayEnvelope Q n
  have hA : 0≤A := tsum_nonneg (rayEnvelope_nonnegative Q hQ)
  have hK : ∀ w∈Icc 0 μ,‖K w‖≤w*A := fun w hw=>
    actual_ray_kernel_linear_bound g ⟨hi,B,hB,hgB⟩ hgc d Q hQ (fun s _=>(hgB s).trans hBQ) hdQ w ⟨hw.1,hw.2.trans hμQ⟩
  have hreg := rayHistory_continuous_away_endpoints f a hfc (hcont.mono (fun t ht=>⟨ht.1,ht.2.trans_lt haμ⟩))
  have hKc : Continuous K := actual_rayKernel_continuous g ⟨hi,B,hB,hgB⟩ hgc a hreg d Q hQ hdQ
  have hfM : ∀ s∈Ioo a μ,‖f s‖≤3/(μ-s)*M := by
    intro s hs
    have hf := actual_real_resonance_inverse_bound c C q hc3 hC hq hc s (ha.trans hs.1.le) hs.2
    change ‖f s‖≤3/(μ-s)*‖G s‖ at hf
    exact hf.trans (mul_le_mul_of_nonneg_left (hGM s ⟨hs.1.le,hs.2⟩) (div_nonneg (by norm_num) (sub_nonneg.mpr hs.2.le)))
  have hlim := realLeftVolterraIntegral_limit f K a μ A M ha0 haμ hA hM hcont hKc hK hfM
  have hBcont : Continuous (rayNonlinear d g) := actual_real_cutoff_source_continuous c C q hc3 hC hq hc a ha0 haμ
  refine ⟨rayNonlinear d g μ+∫ s in Ioo a μ,wienerConvolution (f s) (K (μ-s)),?_⟩
  have hsum := (hBcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (a:=μ) (s:=Iio μ))).add hlim
  apply Filter.Tendsto.congr' _ hsum
  have hev1 : ∀ᶠ t : ℝ in nhds μ,a<t := isOpen_Ioi.mem_nhds (show μ∈Ioi a from haμ)
  have hev : ∀ᶠ t in nhdsWithin μ (Iio μ),a<t ∧ t<μ :=
    (hev1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  filter_upwards [hev] with t ht
  exact (actual_real_source_split c C q hc3 hC hq hc a t ha0 ht.1.le ht.2 (ht.2.le.trans ha2)).symm

end KGActual
#print axioms KGActual.actual_first_resonance_real_left_source_limit
