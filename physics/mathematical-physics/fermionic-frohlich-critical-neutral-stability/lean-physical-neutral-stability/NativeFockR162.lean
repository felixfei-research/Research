import NativeFockR159
import Mathlib.Analysis.Distribution.FourierSchwartz
noncomputable section
set_option maxHeartbeats 2200000
open Set Filter MeasureTheory Metric Function Real
open scoped Topology BigOperators ENNReal NNReal InnerProductSpace FourierTransform SchwartzMap
namespace NeutralFrohlichFock
open LondonLower NeutralFrohlichGram NeutralFrohlichSplit NeutralFrohlichLT
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℝ V][FiniteDimensional ℝ V]
  [MeasurableSpace V][BorelSpace V]
local instance :InnerProductSpace ℝ ℂ:=InnerProductSpace.rclikeToReal ℂ _

theorem physical_fourier_conjugate (f:V→ℂ)(hf:Integrable f volume)(ξ:V):
    𝓕 (fun x=>starRingEnd ℂ (f x)) ξ=starRingEnd ℂ (𝓕⁻ f ξ):=by
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,Real.fourierIntegral_eq',Real.fourierIntegral_eq']
  have hi:Integrable (fun v:V=>Complex.exp (↑(-2*Real.pi*inner ℝ v (-ξ))*Complex.I)•f v) volume:=by
    have H:(fun v:V=>Complex.exp (↑(-2*Real.pi*inner ℝ v (-ξ))*Complex.I)•f v)=
        (fun v=> (Real.fourierChar (-inner ℝ v (-ξ))) • f v):=by
      funext v
      simp only [Circle.smul_def,Real.fourierChar_apply]
      ring_nf
    rw [H]
    exact (fourierIntegral_convergent_iff (-ξ)).2 hf
  change _=Complex.conjCLE.toContinuousLinearMap (∫v:V,Complex.exp (↑(-2*Real.pi*inner ℝ v (-ξ))*Complex.I)•f v)
  rw [←Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards with x
  simp only [inner_neg_right,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,smul_eq_mul,map_mul,←Complex.exp_conj,Complex.conj_ofReal,Complex.conj_I]
  congr 2
  push_cast
  ring

theorem physical_fourier_pairing (f g:V→ℂ)(hf:Integrable f volume)(hg:Integrable g volume):
    (∫ ξ,𝓕 f ξ*g ξ)=(∫ x,f x*𝓕 g x):=by
  have H:=VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L:=innerₗ V) Real.continuous_fourierChar
    (by exact continuous_fst.inner continuous_snd) hf hg
  have Hflip:(innerₗ V).flip=innerₗ V:=by
    ext x y
    exact real_inner_comm x y
  rw [Hflip] at H
  simpa only [Real.fourierIntegral_eq,smul_eq_mul,VectorFourier.fourierIntegral,innerₗ_apply] using H

/-- The stock Schwartz Fourier transform is an actual L² isometry: derived
from the genuine Fourier integral, inversion, and Fubini, not postulated
as a Plancherel premise. The frequency convention is exp(-2π i x·ξ). -/
theorem physical_schwartz_fourier_integral_sq (f:𝓢(V,ℂ)):
    (∫x:V, ‖((SchwartzMap.fourierTransformCLE ℂ) f) x‖^2)=(∫x:V, ‖f x‖^2):=by
  let F:𝓢(V,ℂ):=(SchwartzMap.fourierTransformCLE ℂ) f
  have hF:Integrable (𝓕 (f:V→ℂ)) volume:=F.integrable
  have hC:Integrable (fun x=>starRingEnd ℂ (𝓕 (f:V→ℂ) x)) volume:=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hF
  have H:=physical_fourier_pairing (f:V→ℂ) (fun x=>starRingEnd ℂ (𝓕 (f:V→ℂ) x)) f.integrable hC
  simp_rw [physical_fourier_conjugate _ hF] at H
  rw [Continuous.fourier_inversion f.continuous f.integrable hF] at H
  change (∫x:V,‖F x‖^2)=_
  have hRe:=congrArg Complex.re H
  simp_rw [mul_comm _ (starRingEnd ℂ _),RCLike.conj_mul] at hRe
  change (Complex.reCLM (∫x:V,(‖F x‖^2:ℂ)))=Complex.reCLM (∫x:V,(‖f x‖^2:ℂ)) at hRe
  have hiF:Integrable (fun x:V=>(‖F x‖^2:ℝ)) volume:= (F.memLp 2).integrable_norm_pow (by norm_num)
  have hif:Integrable (fun x:V=>(‖f x‖^2:ℝ)) volume:= (f.memLp 2).integrable_norm_pow (by norm_num)
  simp only [←Complex.ofReal_pow] at hRe
  change Complex.reCLM (∫x:V,Complex.ofRealCLM (‖F x‖^2))=Complex.reCLM (∫x:V,Complex.ofRealCLM (‖f x‖^2)) at hRe
  rw [←Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hiF),←Complex.reCLM.integral_comp_comm (Complex.ofRealCLM.integrable_comp hif)] at hRe
  simpa only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.reCLM_apply] using hRe


theorem physical_schwartz_Lp_norm_sq (f:𝓢(V,ℂ)):
    ‖f.toLp 2 (volume:Measure V)‖^2=∫x:V,‖f x‖^2:=by
  change ‖(f.memLp 2 (volume:Measure V)).toLp (f:V→ℂ)‖^2=_
  exact lp_sq_norm_actual_integral (f:V→ℂ) (f.memLp 2 (volume:Measure V))

theorem physical_schwartz_fourier_norm (f:𝓢(V,ℂ)):
    ‖((SchwartzMap.fourierTransformCLE ℂ) f).toLp 2 (volume:Measure V)‖=‖f.toLp 2 (volume:Measure V)‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [physical_schwartz_Lp_norm_sq,physical_schwartz_Lp_norm_sq]
  exact physical_schwartz_fourier_integral_sq f

end NeutralFrohlichFock
