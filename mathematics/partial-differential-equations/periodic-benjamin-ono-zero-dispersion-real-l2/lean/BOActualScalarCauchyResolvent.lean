import BOActualSpectralMass
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Literal complex scalar Cauchy transform of the positive spectral
probability measure, not a postulated nonvanishing condition.
The uniformly positive imaginary bound and the high imaginary
spectral asymptotic in Eq. (3) are verified by Bochner integration. -/
set_option maxHeartbeats 2400000
noncomputable section
open MeasureTheory Set Filter Topology Complex
open scoped ComplexConjugate ENNReal
namespace BOActual

def actualCauchyKernel (u v s:ℝ):ℂ:=((s:ℂ)-((u:ℂ)+(v:ℂ)*I))⁻¹
def actualCauchyTransform (μ:Measure ℝ) (u v:ℝ):ℂ:=∫ s,actualCauchyKernel u v s ∂μ

theorem actual_Cauchy_denominator_norm (u v s:ℝ) (hv:0<v):
    v≤‖(s:ℂ)-((u:ℂ)+(v:ℂ)*I)‖ := by
  have h:=Complex.abs_im_le_norm ((s:ℂ)-((u:ℂ)+(v:ℂ)*I))
  simpa [abs_of_nonneg hv.le] using h

theorem actual_Cauchy_kernel_norm (u v:ℝ) (hv:0<v) (s:ℝ):
    ‖actualCauchyKernel u v s‖≤1/v := by
  rw [actualCauchyKernel,norm_inv,one_div]
  exact inv_le_inv₀ (by linarith [actual_Cauchy_denominator_norm u v s hv]) hv |>.mpr
    (actual_Cauchy_denominator_norm u v s hv)

theorem actual_Cauchy_kernel_integrable (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (u v:ℝ) (hv:0<v):Integrable (actualCauchyKernel u v) μ := by
  apply Integrable.of_bound (((Complex.continuous_ofReal.measurable.sub measurable_const).inv).aestronglyMeasurable) (1/v)
  exact ae_of_all _ (actual_Cauchy_kernel_norm u v hv)

theorem actual_Cauchy_kernel_im (u v s:ℝ):
    (actualCauchyKernel u v s).im=actualCauchyImagKernel u v s := by
  unfold actualCauchyKernel actualCauchyImagKernel
  rw [Complex.inv_im]
  simp only [Complex.sub_im,Complex.ofReal_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,
    Complex.I_im,Complex.I_re,mul_one,zero_mul,add_zero,zero_add,zero_sub,neg_neg]
  congr 1
  rw [Complex.normSq_apply]
  simp [pow_two]

theorem actual_Cauchy_transform_im (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (u v:ℝ) (hv:0<v):
    (actualCauchyTransform μ u v).im=∫ s,actualCauchyImagKernel u v s ∂μ := by
  unfold actualCauchyTransform
  change Complex.imCLM (∫ s,actualCauchyKernel u v s ∂μ)=_
  rw [←Complex.imCLM.integral_comp_comm (actual_Cauchy_kernel_integrable μ u v hv)]
  exact integral_congr_ae (ae_of_all _ (actual_Cauchy_kernel_im u v))

theorem actual_Cauchy_limit_nonzero {ι:Type*} (l:Filter ι) [NeBot l]
    (μ:ι→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)] (u v L C:ℝ)
    (hv:0<v) (hL:0<L) (hC:0≤C) (hL2:2*C≤L^2)
    (hI:∀ j,Integrable (fun s:ℝ=>s^2) (μ j))
    (hM:∀ j,(∫ s:ℝ,s^2 ∂μ j)≤C)
    (m:ℂ) (hT:Tendsto (fun j=>actualCauchyTransform (μ j) u v) l (𝓝 m)):
    m≠0 := by
  have hLower j:=actual_Cauchy_imag_uniform_lower (μ j) u v L C hv hL hC hL2 (hI j) (hM j)
  have hIm:Tendsto (fun j=>(actualCauchyTransform (μ j) u v).im) l (𝓝 m.im):=
    (Complex.continuous_im.tendsto m).comp hT
  have hBound:v/(2*((L+|u|)^2+v^2))≤m.im:=ge_of_tendsto hIm
    (Eventually.of_forall fun j=>by rw [actual_Cauchy_transform_im (μ j) u v hv];exact (hLower j).2)
  have hPos:0<v/(2*((L+|u|)^2+v^2)):=by positivity
  intro hm
  rw [hm,Complex.zero_im] at hBound
  linarith only [hPos,hBound]

theorem actual_spectral_first_moment_bound (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hI:Integrable (fun s:ℝ=>s^2) μ):
    (∫ s:ℝ,|s| ∂μ)≤Real.sqrt (∫ s:ℝ,s^2 ∂μ) := by
  have hM:MemLp (fun s:ℝ=>s) 2 μ:=(memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hI
  have hAbs:Integrable (fun s:ℝ=>|s|) μ:=by simpa only [Real.norm_eq_abs] using (hM.integrable (by norm_num)).norm
  let a:=∫ s:ℝ,|s| ∂μ
  have ha:0≤a:=integral_nonneg fun _=>abs_nonneg _
  have hQ:0≤∫ s:ℝ,s^2 ∂μ:=integral_nonneg fun _=>sq_nonneg _
  have hV:0≤∫ s:ℝ,(|s|-a)^2 ∂μ:=integral_nonneg fun _=>sq_nonneg _
  have hEq:(∫ s:ℝ,(|s|-a)^2 ∂μ)=(∫ s:ℝ,s^2 ∂μ)-a^2:=by
    simp_rw [sub_sq,sq_abs]
    have hfun:(fun s:ℝ=>s^2-2 * |s| * a+a^2)=(fun s:ℝ=>s^2-(2*a) * |s|+a^2):=by funext s;ring
    rw [hfun]
    have h1:Integrable (fun s:ℝ=>s^2-(2*a)*|s|) μ:=hI.sub (hAbs.const_mul (2*a))
    have h2:Integrable (fun _s:ℝ=>a^2) μ:=integrable_const _
    rw [integral_add h1 h2,integral_sub hI (hAbs.const_mul (2*a)),integral_const_mul,
      integral_const,measureReal_univ_eq_one,one_smul]
    change (∫ s:ℝ,s^2 ∂μ)-2*a*a+a^2=_
    ring
  rw [hEq] at hV
  have hS:=Real.sq_sqrt hQ
  nlinarith [Real.sqrt_nonneg (∫ s:ℝ,s^2 ∂μ)]

theorem actual_Cauchy_imag_high_error (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (Y:ℝ) (hY:0<Y) (hI:Integrable (fun s:ℝ=>s^2) μ):
    ‖1+(Y:ℂ)*I*actualCauchyTransform μ 0 Y‖≤
      Real.sqrt (∫ s:ℝ,s^2 ∂μ)/Y := by
  let k:=actualCauchyKernel 0 Y
  let q(s:ℝ):ℂ:=1+(Y:ℂ)*I*k s
  have hk:Integrable k μ:=actual_Cauchy_kernel_integrable μ 0 Y hY
  have hq:Integrable q μ:=(integrable_const 1).add (hk.const_mul ((Y:ℂ)*I))
  have hEq:(∫ s,q s ∂μ)=1+(Y:ℂ)*I*actualCauchyTransform μ 0 Y:=by
    unfold q actualCauchyTransform
    rw [integral_add (integrable_const _) (hk.const_mul _),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  have hp (s:ℝ):‖q s‖≤|s|/Y:=by
    have hn:((s:ℂ)-(Y:ℂ)*I)≠0:=by
      intro hz
      have h:=congrArg Complex.im hz
      simp at h
      exact hY.ne' h
    have he:q s=(s:ℂ)/((s:ℂ)-(Y:ℂ)*I):=by
      unfold q k actualCauchyKernel
      simp only [Complex.ofReal_zero,zero_add]
      field_simp [hn]
      ring
    rw [he,norm_div,Complex.norm_real,Real.norm_eq_abs]
    apply div_le_div_of_nonneg_left (abs_nonneg s) hY
    simpa only [Complex.ofReal_zero,zero_add] using actual_Cauchy_denominator_norm 0 Y s hY
  have hM:MemLp (fun s:ℝ=>s) 2 μ:=(memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr hI
  have hA:Integrable (fun s:ℝ=>|s|/Y) μ:=by
    simpa only [Real.norm_eq_abs,div_eq_mul_inv] using ((hM.integrable (by norm_num)).norm).mul_const Y⁻¹
  rw [←hEq]
  calc
    _≤∫ s,‖q s‖ ∂μ:=norm_integral_le_integral_norm _
    _≤∫ s,|s|/Y ∂μ:=integral_mono hq.norm hA hp
    _=(∫ s:ℝ,|s| ∂μ)/Y:=integral_div _ _
    _≤_:=div_le_div_of_nonneg_right (actual_spectral_first_moment_bound μ hI) hY.le

#print axioms BOActual.actual_Cauchy_denominator_norm
#print axioms BOActual.actual_Cauchy_kernel_norm
#print axioms BOActual.actual_Cauchy_kernel_integrable
#print axioms BOActual.actual_Cauchy_kernel_im
#print axioms BOActual.actual_Cauchy_transform_im
#print axioms BOActual.actual_Cauchy_limit_nonzero
#print axioms BOActual.actual_spectral_first_moment_bound
#print axioms BOActual.actual_Cauchy_imag_high_error
end BOActual
