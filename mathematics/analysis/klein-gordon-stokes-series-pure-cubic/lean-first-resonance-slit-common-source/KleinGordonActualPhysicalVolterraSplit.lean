import KleinGordonAnalyticCutoffForcing
import KleinGordonPhysicalKernelZero

open scoped ENNReal NNReal
open Set Filter MeasureTheory intervalIntegral
namespace KGActual
local instance : Fact (1≤(1:ℝ≥0∞)) := ⟨le_rfl⟩
set_option maxHeartbeats 1600000

theorem wholeDomainRay_continuous (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j) (p : ℂ) (hp : p∈FirstOpenDomain) :
    ContinuousOn (complexDiskRayField c C q hc3 hC hq hc p) (Icc 0 1) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  have hU : ContinuousOn (fun t : ℝ=>U ((t:ℂ)*p)) (Icc 0 1) := by
    intro t ht
    have hh := diskExtendedBorel_analyticAt_domain c C q hc3 hC hq hc ((t:ℂ)*p) (firstOpenDomain_scale p hp t ht)
    have hmap : ContinuousAt (fun t : ℝ=>(t:ℂ)*p) t := by fun_prop
    have hUc : ContinuousAt U ((t:ℂ)*p) := hh.continuousAt
    exact (ContinuousAt.comp (f:=fun t : ℝ => (t:ℂ)*p) (g:=U) (x:=t) hUc hmap).continuousWithinAt
  exact ((continuousOn_const (c:=p)).smul hU).congr (fun t ht=>by simp [complexDiskRayField,ht.1,U])

/-- The exact full physical nonlinear source is the known holomorphic
cutoff forcing plus the linear tail integral with the actual physical
derivative kernel, along the straight complex ray. -/
theorem actual_physical_radial_Volterra_split (c : ℕ→ℂ) (C q : ℝ) (hc3 : c 3=1/3)
    (hC : 0≤C) (hq : 0≤q) (hc : ∀ j,3≤j→Odd j→‖c j‖≤C*q^j)
    (a : ℝ) (ha : 1/2≤a) (ha1 : a≤1)
    (p : ℂ) (hp : p∈FirstOpenDomain) (hp0 : p≠0) :
    let U := diskExtendedBorel c C q hc3 hC hq hc
    let K := analyticPhysicalDerivativeKernel c U
    nonlinearAnalyticSource c U p=physicalCutoffForcing c C q hc3 hC hq hc a p+
      ∫ t in a..1,p • wienerConvolution (U ((t:ℂ)*p)) (K (((1-t:ℝ):ℂ)*p)) := by
  let U := diskExtendedBorel c C q hc3 hC hq hc
  let K := analyticPhysicalDerivativeKernel c U
  let d := shiftedOddCoefficient c
  let f := complexDiskRayField c C q hc3 hC hq hc p
  let g := rayHistory f a
  let F := rayHistory f 1
  have hfc := complexDiskRayField_causal c C q hc3 hC hq hc p
  have hcont := wholeDomainRay_continuous c C q hc3 hC hq hc p hp
  have hF : BoundedIntegrable F := causal_history_bounded_on_segment f hfc 1 zero_le_one hcont
  have hFc : Causal F := rayHistory_causal f hfc 1
  have hG : BoundedIntegrable g := causal_history_bounded_on_segment f hfc a (by linarith)
    (hcont.mono (fun t ht=>⟨ht.1,ht.2.trans ha1⟩))
  have hgc : Causal g := rayHistory_causal f hfc a
  have ha0 : 0≤a := by linarith
  have hcut : rayHistory F a=g := by
    funext s
    by_cases hs : s≤a
    · exact (rayHistory_agree F a s hs).symm.trans ((rayHistory_agree f 1 s (hs.trans ha1)).symm.trans (rayHistory_agree f a s hs))
    · simp [F,g,rayHistory,show s∉Iic a from hs]
  obtain ⟨hi,B,hB,hFB⟩ := hF
  obtain ⟨hgint,Bg,hBg,hgB⟩ := hG
  obtain ⟨L,hL,hcoef⟩ := shiftedOddCoefficient_growth c C q hq hc
  let Q := max L (max B Bg)
  have hQ : 1≤Q := hL.trans (le_max_left _ _)
  have hLQ : L≤Q := le_max_left _ _
  have hBQ : B≤Q := (le_max_left _ _).trans (le_max_right _ _)
  have hBgQ : Bg≤Q := (le_max_right _ _).trans (le_max_right _ _)
  have hdQ : ∀ n,‖d n‖≤Q^(n+1) := fun n=>(hcoef n).trans (pow_le_pow_left₀ (by linarith) hLQ _)
  have hsplit := actual_ray_known_history_forcing F ⟨hi,B,hB,hFB⟩ hFc a Q ha0 hQ
    (fun s _=>(hFB s).trans hBQ) d hdQ 1 ⟨ha1,hQ⟩ (by linarith)
  rw [hcut] at hsplit
  have hFmatch : ∀ t∈Icc 0 1,F t=p • U ((t:ℂ)*p) := by
    intro t ht
    rw [show F t=f t from (rayHistory_agree f 1 t ht.2).symm]
    simp [f,complexDiskRayField,ht.1,U]
  have hgmatch : ∀ t∈Icc 0 a,g t=p • U ((t:ℂ)*p) := by
    intro t ht
    rw [show g t=f t from (rayHistory_agree f a t ht.2).symm]
    simp [f,complexDiskRayField,ht.1,U]
  have hs : Summable (fun j=>‖if 3≤j ∧ Odd j then c j • analyticBorelFold U j p else 0‖) := by
    rcases hp with hn|hd
    · exact (actual_extended_nonreal_integral_equation c C q hc3 hC hq hc p hn).2.1
    · have hgood : diskRayGood 1 p := by
        refine ⟨hp0,?_⟩
        simpa only [one_pow,mul_one,firstOddResonance_sq] using (sq_lt_sq₀ (norm_nonneg p) ((norm_nonneg p).trans hd.le)).2 hd
      exact (actual_disk_integral_equation c C q hc3 hC hq hc p hgood).2.1
  have he := actual_ray_source_matches_complex c U p F 1 hFc hFmatch 1 ⟨zero_le_one,le_rfl⟩ (by simpa only [Complex.ofReal_one,one_mul] using hs)
  have hsource : rayNonlinear d F 1=p • nonlinearAnalyticSource c U p := by simpa only [Complex.ofReal_one,one_mul] using he
  have hconv : (∫ t in a..1,wienerConvolution (F t) (rayDerivativeKernel d g (1-t)))=
      p • ∫ t in a..1,p • wienerConvolution (U ((t:ℂ)*p)) (K (((1-t:ℝ):ℂ)*p)) := by
    rw [←intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ha1] at ht
    have ht1 : t∈Icc 0 1 := ⟨ha0.trans ht.1,ht.2⟩
    have hw : 1-t∈Icc 0 a := ⟨by linarith [ht.2],by linarith [ht.1,ha]⟩
    have hker := actual_ray_kernel_matches_complex c U p hp0 g ⟨hgint,Bg,hBg,hgB⟩ hgc a (1-t) Q hw
      (by linarith [hw.1,ht1.1,hQ]) hQ (fun s _=>(hgB s).trans hBgQ) hdQ hgmatch
    change wienerConvolution (F t) (rayDerivativeKernel d g (1-t))=p • p • wienerConvolution (U ((t:ℂ)*p)) (K (((1-t:ℝ):ℂ)*p))
    rw [hFmatch t ht1,hker,wienerConvolution_smul_left,wienerConvolution_smul_right]
  rw [hsource,hconv] at hsplit
  change nonlinearAnalyticSource c U p=_
  have h := congrArg (fun v : Wiener=>p⁻¹ • v) hsplit
  simpa [physicalCutoffForcing,g,d,smul_add,smul_smul,←mul_assoc,inv_mul_cancel₀ hp0] using h

end KGActual
#print axioms KGActual.actual_physical_radial_Volterra_split
