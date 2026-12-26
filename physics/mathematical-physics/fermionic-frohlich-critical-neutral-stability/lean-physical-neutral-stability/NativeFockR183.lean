import NativeFockR181
import NativeFockR182
noncomputable section
set_option maxHeartbeats 2100000
open Real Set Filter MeasureTheory Metric Function
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT

theorem physical_gaussian_spatial_integrable (t:ℝ)(ht:0<t):
    Integrable (physicalGaussian t) volume:=by
  have h:=GaussianFourier.integral_rexp_neg_mul_sq_norm (V:=PhysSpace) (b:=Real.pi*t) (by positivity)
  have H:(fun v:PhysSpace=>Real.exp (-(Real.pi*t)*‖v‖^2))=physicalGaussian t:=by
    funext v
    unfold physicalGaussian
    congr 1
    ring
  rw [H] at h
  by_contra hi
  rw [integral_undef hi] at h
  have hPos:0<(Real.pi/(Real.pi*t))^(Module.finrank ℝ PhysSpace/2:ℝ):=by positivity
  exact hPos.ne' h.symm

theorem physical_laplace_ae_nonzero:∀ᵐ x ∂(volume:Measure PhysSpace),x≠0:=by
  rw [ae_iff]
  simp

theorem physical_gaussian_parameter_joint (f:𝓢(PhysSpace,ℂ)):
    Integrable (fun z:PhysSpace×ℝ=>physicalGaussian z.2 z.1 • f z.1)
      ((volume:Measure PhysSpace).prod (volume.restrict (Ioi 0))) :=by
  let ν:=volume.restrict (Ioi (0:ℝ))
  let F:=fun z:PhysSpace×ℝ=>physicalGaussian z.2 z.1 • f z.1
  have hM:Continuous F:=by unfold F physicalGaussian;fun_prop
  apply (integrable_prod_iff hM.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [physical_laplace_ae_nonzero] with x hx
    have hr:0<‖x‖:=norm_pos_iff.mpr hx
    have H:=physical_gaussian_laplace_integrable ‖x‖ hr
    have hG:Integrable (fun t=>physicalGaussian t x) ν:=H
    change Integrable (fun t=>physicalGaussian t x • f x) ν
    exact hG.smul_const (f x)
  · have hdom:Integrable (fun x:PhysSpace=>Real.pi⁻¹*(physicalRieszWeight 2 x*‖f x‖)) volume:=
      (physical_riesz_schwartz_integrable f 2 (by norm_num) le_rfl).const_mul _
    apply hdom.congr
    filter_upwards [physical_laplace_ae_nonzero] with x hx
    have hr:=norm_pos_iff.mpr hx
    change Real.pi⁻¹*(physicalRieszWeight 2 x*‖f x‖)=∫ t,‖F (x,t)‖ ∂ν
    have hEq:(∫ t,‖F (x,t)‖ ∂ν)=(∫ t,physicalGaussian t x ∂ν)*‖f x‖:=by
      rw [←integral_mul_const]
      apply integral_congr_ae
      filter_upwards with t
      unfold F
      change ‖physicalGaussian t x • f x‖=physicalGaussian t x*‖f x‖
      rw [norm_smul,Real.norm_of_nonneg (show 0≤physicalGaussian t x from Real.exp_nonneg _)]
    rw [hEq]
    change Real.pi⁻¹*(physicalRieszWeight 2 x*‖f x‖)=(∫t in Ioi (0:ℝ),Real.exp (-(Real.pi*t*‖x‖^2)))*‖f x‖
    rw [physical_gaussian_laplace ‖x‖ hr]
    unfold physicalRieszWeight
    rw [mul_inv]
    ring

theorem physical_gaussian_hat_parameter_joint (f:𝓢(PhysSpace,ℂ)):
    Integrable (fun z:PhysSpace×ℝ=>physicalGaussianHat z.2 z.1 • f z.1)
      ((volume:Measure PhysSpace).prod (volume.restrict (Ioi 0))) :=by
  let ν:=volume.restrict (Ioi (0:ℝ))
  let F:=fun z:PhysSpace×ℝ=>physicalGaussianHat z.2 z.1 • f z.1
  have hM:Measurable F:=by unfold F physicalGaussianHat;fun_prop
  apply (integrable_prod_iff hM.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [physical_laplace_ae_nonzero] with x hx
    have hr:0<‖x‖:=norm_pos_iff.mpr hx
    have H:=physical_gaussian_hat_laplace_integrable ‖x‖ hr
    have hG:Integrable (fun t=>physicalGaussianHat t x) ν:=H
    change Integrable (fun t=>physicalGaussianHat t x • f x) ν
    exact hG.smul_const (f x)
  · have hdom:=physical_riesz_schwartz_integrable f 1 le_rfl (by norm_num)
    apply hdom.congr
    filter_upwards [physical_laplace_ae_nonzero] with x hx
    have hr:=norm_pos_iff.mpr hx
    change physicalRieszWeight 1 x*‖f x‖=∫ t,‖F (x,t)‖ ∂ν
    have hEq:(∫ t,‖F (x,t)‖ ∂ν)=(∫ t,physicalGaussianHat t x ∂ν)*‖f x‖:=by
      rw [←integral_mul_const]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      unfold F
      have ht':0<t:=ht
      change ‖physicalGaussianHat t x • f x‖=physicalGaussianHat t x*‖f x‖
      rw [norm_smul,Real.norm_of_nonneg (show 0≤physicalGaussianHat t x by unfold physicalGaussianHat;positivity)]
    rw [hEq]
    change physicalRieszWeight 1 x*‖f x‖=(∫t in Ioi (0:ℝ),t^(-3/2:ℝ)*Real.exp (-(Real.pi*‖x‖^2/t)))*‖f x‖
    rw [physical_gaussian_hat_laplace ‖x‖ hr]
    simp [physicalRieszWeight]

theorem physical_gaussian_laplace_schwartz (f:𝓢(PhysSpace,ℂ)):
    (∫x:PhysSpace,(Real.pi⁻¹*physicalRieszWeight 2 x)•f x)=
    ∫x:PhysSpace,∫t in Ioi (0:ℝ),physicalGaussian t x•f x:=by
  apply integral_congr_ae
  filter_upwards [physical_laplace_ae_nonzero] with x hx
  rw [integral_smul_const]
  change (Real.pi⁻¹*physicalRieszWeight 2 x)•f x=(∫t in Ioi (0:ℝ),Real.exp (-(Real.pi*t*‖x‖^2)))•f x
  rw [physical_gaussian_laplace ‖x‖ (norm_pos_iff.mpr hx)]
  unfold physicalRieszWeight
  rw [mul_inv]

theorem physical_gaussian_hat_laplace_schwartz (f:𝓢(PhysSpace,ℂ)):
    (∫x:PhysSpace,physicalRieszWeight 1 x•f x)=
    ∫x:PhysSpace,∫t in Ioi (0:ℝ),physicalGaussianHat t x•f x:=by
  apply integral_congr_ae
  filter_upwards [physical_laplace_ae_nonzero] with x hx
  rw [integral_smul_const]
  change physicalRieszWeight 1 x•f x=(∫t in Ioi (0:ℝ),t^(-3/2:ℝ)*Real.exp (-(Real.pi*‖x‖^2/t)))•f x
  rw [physical_gaussian_hat_laplace ‖x‖ (norm_pos_iff.mpr hx)]
  simp [physicalRieszWeight]

/-- Exact 3D distributional Fourier identity for the inverse-square kernel
tested against arbitrary Schwartz functions, in the exp(-2π i x·ξ)
convention. The singular measures at x=0 are handled a.e. and both iterated
Gaussian/Laplace integrals are proved absolutely integrable. -/
theorem physical_inverse_square_fourier_distribution (f:𝓢(PhysSpace,ℂ)):
    (∫x:PhysSpace,physicalRieszWeight 2 x•(𝓕 (f:PhysSpace→ℂ)) x)=
      Real.pi • ∫k:PhysSpace,physicalRieszWeight 1 k•f k:=by
  let G:=SchwartzMap.fourierTransformCLE ℂ f
  have H:(∫x:PhysSpace,(Real.pi⁻¹*physicalRieszWeight 2 x)•G x)=∫k:PhysSpace,physicalRieszWeight 1 k•f k:=by
    rw [physical_gaussian_laplace_schwartz,physical_gaussian_hat_laplace_schwartz]
    conv_lhs => rw [integral_integral_swap (physical_gaussian_parameter_joint G)]
    conv_rhs => rw [integral_integral_swap (physical_gaussian_hat_parameter_joint f)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have ht':0<t:=ht
    have hG:Integrable (fun x=>(physicalGaussian t x:ℂ)) volume:=
      Complex.ofRealCLM.integrable_comp (physical_gaussian_spatial_integrable t ht')
    have hp:=physical_fourier_pairing (f:PhysSpace→ℂ) (fun x=>(physicalGaussian t x:ℂ)) f.integrable hG
    simp_rw [physical_gaussian_fourier t ht'] at hp
    change (∫ x,(physicalGaussian t x:ℂ)*𝓕 (f:PhysSpace→ℂ) x)=(∫ x,(physicalGaussianHat t x:ℂ)*f x)
    simpa only [mul_comm] using hp
  have hL:(∫x:PhysSpace,(Real.pi⁻¹*physicalRieszWeight 2 x)•G x)=
      Real.pi⁻¹•∫x:PhysSpace,physicalRieszWeight 2 x•G x:=by
    simp_rw [mul_smul,integral_smul]
  rw [hL] at H
  have H':=congrArg (fun z:ℂ=>Real.pi•z) H
  change Real.pi • (Real.pi⁻¹ • ∫ x:PhysSpace,physicalRieszWeight 2 x • G x)=Real.pi • ∫k:PhysSpace,physicalRieszWeight 1 k•f k at H'
  rw [smul_smul,mul_inv_cancel₀ Real.pi_ne_zero,one_smul] at H'
  exact H'

end NeutralFrohlichFock
