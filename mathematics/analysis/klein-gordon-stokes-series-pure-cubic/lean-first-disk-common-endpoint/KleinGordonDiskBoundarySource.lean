import KleinGordonDiskCutoffFamily

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
open Classical
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

/-- The full analytic nonlinear source has a single finite Wiener-norm
limit at every point of the first resonance circle when approached through
the entire open disk. Both the upper and lower interior approaches are
therefore compatible, including at the two real resonances. No approach
from outside the circle is asserted. -/
theorem actual_first_disk_boundary_source_limit (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (p0 : ℂ) (hp0 : ‖p0‖=firstOddResonance) :
    ∃ G0 : Wiener,
      Tendsto (nonlinearAnalyticSource c (diskExtendedBorel c C q hc3 hC hq hc))
        (nhdsWithin p0 {p : ℂ | ‖p‖<firstOddResonance}) (nhds G0) := by
  let μ := firstOddResonance
  have hμ := firstOddResonance_range
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let d := shiftedOddCoefficient c
  let f := complexDiskRayField c C q hc3 hC hq hc
  obtain ⟨a,ha,ha1,M,hM,hG⟩ := actual_disk_ray_source_uniform_bound c C q hc3 hC hq hc
  have ha0 : 0≤a := by linarith
  have ha2 : 1≤2*a := by linarith
  let g : ℂ→ℝ→Wiener := fun p=>rayHistory (f p) a
  let K : ℂ→ℝ→Wiener := fun p=>rayDerivativeKernel d (g p)
  let H : ℂ→Wiener := fun p=>rayNonlinear d (g p) 1
  let G : ℂ→Wiener := fun p=>rayNonlinear d (f p) 1
  let l := nhdsWithin p0 {p : ℂ | ‖p‖<μ}
  letI : l.IsCountablyGenerated := by dsimp [l];infer_instance
  have hT : Tendsto (fun p:ℂ=>p) l (nhds p0) := nhdsWithin_le_nhds
  have hnorm : Tendsto (fun p:ℂ=>‖p‖) l (nhds ‖p0‖) := continuous_norm.continuousAt.tendsto.comp hT
  have hnear : ∀ᶠ p in l,2≤‖p‖ ∧ ‖p‖<μ := by
    have hpos : ‖p0‖∈Ioi (2:ℝ) := by rw [hp0];exact hμ.1
    have hA := hnorm.eventually (isOpen_Ioi.mem_nhds hpos)
    exact (hA.mono (fun p hp=>le_of_lt hp)).and self_mem_nhdsWithin
  -- Bundle into the closed disk; the default value is never used along l.
  let p0b : ClosedFirstDisk := ⟨p0,by rw [Metric.mem_closedBall,dist_zero_right,hp0]⟩
  let bundle : ℂ→ClosedFirstDisk := fun p=>if hp : ‖p‖≤μ then
    ⟨p,by simpa only [Metric.mem_closedBall,dist_zero_right] using hp⟩ else p0b
  have hbundle : Tendsto bundle l (nhds p0b) := by
    apply tendsto_subtype_rng.2
    apply Filter.Tendsto.congr' _ hT
    filter_upwards [hnear] with p hp
    simp [bundle,hp.2.le]
  have hH : Tendsto H l (nhds (H p0)) := by
    have h := (closedDiskHistory_source_continuous c C q hc3 hC hq hc a ha0 ha1).continuousAt.tendsto.comp hbundle
    apply Filter.Tendsto.congr' _ (show Tendsto (fun p=>H (bundle p)) l (nhds (H p0)) from h)
    filter_upwards [hnear] with p hp
    simp [bundle,hp.2.le]
  have hKlim : ∀ w∈Icc 0 1,Tendsto (fun p=>K p w) l (nhds (K p0 w)) := by
    intro w hw
    have h := (closedDiskHistory_kernel_continuous c C q hc3 hC hq hc a ha0 ha1 w hw).continuousAt.tendsto.comp hbundle
    apply Filter.Tendsto.congr' _ (show Tendsto (fun p=>K (bundle p) w) l (nhds (K p0 w)) from h)
    filter_upwards [hnear] with p hp
    simp [bundle,hp.2.le]
  obtain ⟨B,hB,hUb⟩ := actual_disk_field_compact_bound c C q hc3 hC hq hc (μ*a)
    (by nlinarith [mul_pos (show 0<μ by linarith [hμ.1]) (sub_pos.mpr ha1)])
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let Q := max L (μ*B)
  have hQ : 1≤Q := hL.trans (le_max_left _ _)
  have hBQ : μ*B≤Q := le_max_right _ _
  have hLQ : L≤Q := le_max_left _ _
  have hdQ : ∀ n,‖d n‖≤Q^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
  let A := ∑' n,rayEnvelope Q n
  have hA : 0≤A := tsum_nonneg (rayEnvelope_nonnegative Q hQ)
  have hk : ∀ p : ℂ,‖p‖<μ→∀ w∈Icc 0 1,‖K p w‖≤w*A := by
    intro p hp w hw
    have hg := complexDiskRayHistory_bounded c C q hc3 hC hq hc p a ha0
      ((mul_le_mul_of_nonneg_left ha1.le (norm_nonneg p)).trans_lt (by simpa using hp))
    have hgc := rayHistory_causal (f p) (complexDiskRayField_causal c C q hc3 hC hq hc p) a
    exact actual_ray_kernel_linear_bound (g p) hg hgc d Q hQ
      (fun s _=>(complex_disk_cutoff_uniform_bound c C q hc3 hC hq hc a B ha0 hB hUb p hp.le s).trans hBQ)
      hdQ w ⟨hw.1,hw.2.trans hQ⟩
  let ν := volume.restrict (Ioo a 1)
  let F : ℂ→ℝ→Wiener := fun p s=>wienerConvolution (f p s) (K p (1-s))
  have hFmeas : ∀ᶠ p in l,AEStronglyMeasurable (F p) ν := by
    filter_upwards [hnear] with p hp
    have hp1 : ‖p‖*1<μ := by simpa using hp.2
    have hfc := complexDiskRayField_causal c C q hc3 hC hq hc p
    have hcont := complexDiskRayField_continuous c C q hc3 hC hq hc p 1 zero_le_one hp1
    have hg := complexDiskRayHistory_bounded c C q hc3 hC hq hc p a ha0
      ((mul_le_mul_of_nonneg_left ha1.le (norm_nonneg p)).trans_lt (by simpa using hp.2))
    have hreg := rayHistory_continuous_away_endpoints (f p) a hfc (hcont.mono (fun s hs=>⟨hs.1,hs.2.trans ha1.le⟩))
    have hKc : Continuous (K p) := actual_rayKernel_continuous (g p) hg (rayHistory_causal _ hfc a) a hreg d Q hQ hdQ
    have hfc' : ContinuousOn (f p) (Ioo a 1) := hcont.mono (fun s hs=>⟨ha0.trans hs.1.le,hs.2.le⟩)
    have hKs : ContinuousOn (fun s : ℝ=>K p (1-s)) (Ioo a 1) := (hKc.comp (continuous_const.sub continuous_id)).continuousOn
    exact ((wienerConvolutionCLM.continuous.comp_continuousOn hfc').clm_apply hKs).aestronglyMeasurable measurableSet_Ioo
  have hbound : ∀ᶠ p in l,∀ᵐ s ∂ν,‖F p s‖≤3*A*M := by
    filter_upwards [hnear] with p hp
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=a) (b:=1))] with s hs
    have hsμ : ‖p‖*s<μ := (mul_le_mul_of_nonneg_left hs.2.le (norm_nonneg p)).trans_lt (by simpa using hp.2)
    have hμs : 0<μ-‖p‖*s := sub_pos.mpr hsμ
    have hpS : 1≤‖p‖*s := by
      calc
        1=(2:ℝ)*(1/2) := by norm_num
        _≤‖p‖*s := mul_le_mul hp.1 (ha.trans hs.1.le) (by norm_num) (norm_nonneg p)
    have hf := actual_complex_disk_resonance_inverse_bound c C q hc3 hC hq hc p
      (norm_pos_iff.mp (by linarith [hp.1])) s (by linarith [hs.1,ha]) hpS hsμ
    have hfM : ‖f p s‖≤3/(μ-‖p‖*s)*M := hf.trans (mul_le_mul_of_nonneg_left (hG p hp.1 hp.2 s ⟨hs.1.le,hs.2.le⟩) (by positivity))
    calc
      _ ≤ ‖f p s‖*‖K p (1-s)‖ := wienerConvolution_norm_le _ _
      _ ≤ (3/(μ-‖p‖*s)*M)*((1-s)*A) := mul_le_mul hfM (hk p hp.2 _ ⟨sub_nonneg.mpr hs.2.le,by linarith [ha0,hs.1]⟩) (norm_nonneg _) (by positivity)
      _ = (3*A*M)*((1-s)/(μ-‖p‖*s)) := by ring
      _ ≤ 3*A*M := by
        have hr : (1-s)/(μ-‖p‖*s)≤1 := by
          apply (div_le_one hμs).2
          nlinarith [mul_nonneg (show 0≤‖p‖-1 by linarith [hp.1]) (sub_nonneg.mpr hs.2.le)]
        simpa using mul_le_mul_of_nonneg_left hr (show 0≤3*A*M by positivity)
  have hlim : ∀ᵐ s ∂ν,Tendsto (fun p=>F p s) l (nhds (F p0 s)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=a) (b:=1))] with s hs
    have hs0 : 0≤s := ha0.trans hs.1.le
    have hz : ‖(s:ℂ)*p0‖<μ := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs0,hp0]
      exact (mul_lt_mul_of_pos_right hs.2 (by linarith [hμ.1])).trans_eq (one_mul _)
    have hU := (actual_diskExtendedBorel_analyticAt_inside c C q hc3 hC hq hc _ hz).continuousAt
    have hsm : ContinuousAt (fun p:ℂ=>(s:ℂ)*p) p0 := by fun_prop
    have hUs : ContinuousAt (fun p:ℂ=>U ((s:ℂ)*p)) p0 := hU.comp hsm
    have hf : Tendsto (fun p=>f p s) l (nhds (f p0 s)) := by
      simpa only [f,complexDiskRayField,if_pos hs0] using hT.smul (hUs.tendsto.comp hT)
    have hK := hKlim (1-s) ⟨sub_nonneg.mpr hs.2.le,by linarith [ha0,hs.1]⟩
    have hcPair : Continuous (fun x : Wiener × Wiener=>wienerConvolution x.1 x.2) :=
      (wienerConvolutionCLM.continuous.comp continuous_fst).clm_apply continuous_snd
    exact hcPair.continuousAt.tendsto.comp (hf.prodMk_nhds hK)
  have hI : Integrable (fun _ : ℝ=>3*A*M) ν := by
    letI : IsFiniteMeasure ν := ⟨by dsimp [ν];rw [Measure.restrict_apply_univ];exact measure_Ioo_lt_top⟩
    exact integrable_const (3*A*M)
  have hDCT : Tendsto (fun p : ℂ=>∫ s,F p s ∂ν) l (nhds (∫ s,F p0 s ∂ν)) :=
    @tendsto_integral_filter_of_dominated_convergence ℝ Wiener _ _ _ ν ℂ l _ F (F p0) (fun _=>3*A*M) hFmeas hbound hI hlim
  have hGlim : Tendsto G l (nhds (H p0+∫ s,F p0 s ∂ν)) := by
    apply Filter.Tendsto.congr' _ (hH.add hDCT)
    filter_upwards [hnear] with p hp
    have he := actual_complex_source_split c C q hc3 hC hq hc p a 1 ha0 ha1.le (by simpa using hp.2) ha2
    change H p+∫ s,F p s ∂ν=G p
    rw [show G p=H p+∫ s in a..1,F p s from he]
    congr 1
    rw [intervalIntegral.integral_of_le ha1.le,MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine ⟨p0⁻¹ • (H p0+∫ s,F p0 s ∂ν),?_⟩
  have hp0n : p0≠0 := norm_pos_iff.mp (by rw [hp0];linarith [hμ.1])
  have hInv : Tendsto (fun p:ℂ=>p⁻¹) l (nhds p0⁻¹) :=
    (continuousAt_id.inv₀ hp0n).tendsto.comp hT
  apply Filter.Tendsto.congr' _ (hInv.smul hGlim)
  filter_upwards [hnear] with p hp
  have hp0' : p≠0 := norm_pos_iff.mp (by linarith [hp.1])
  obtain ⟨_,he,_⟩ := complex_disk_ray_mode_eq c C q hc3 hC hq hc p hp0' 1 zero_lt_one (by simpa using hp.2)
  change p⁻¹ • G p=nonlinearAnalyticSource c U p
  rw [show G p=p • nonlinearAnalyticSource c U p by simpa only [Complex.ofReal_one,one_mul] using he,
    smul_smul,inv_mul_cancel₀ hp0',one_smul]

end KGActual
#print axioms KGActual.actual_first_disk_boundary_source_limit
