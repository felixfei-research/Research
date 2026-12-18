import WassersteinCDFDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal NNReal
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1500000

def inverseSite (x u : ℝ) : ℂ := Complex.exp (-((x:ℂ)*(u:ℂ)*Complex.I))

theorem norm_inverseSite (x u : ℝ) : ‖inverseSite x u‖=1 := by
  simp [inverseSite,Complex.norm_exp,Complex.mul_re,Complex.mul_im]

theorem half_gaussian_exact_inverse (x : ℝ) :
    (∫ u : ℝ, inverseSite x u * Complex.exp (-((u:ℂ)^2)/4)) =
      ((2*Real.pi*gaussianPDFReal 0 (1/2) x:ℝ):ℂ) := by
  have H := fourierIntegral_gaussian (b := (1:ℂ)/4) (by norm_num) (-(x:ℂ))
  convert H using 1
  · congr 1
    funext u
    unfold inverseSite
    congr 1 <;> congr 1 <;> ring
  · rw [gaussianPDFReal_def]
    simp only [sub_zero,NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    have E : 2*Real.pi*(1/2)=Real.pi := by ring
    rw [E]
    push_cast
    have h : (Real.pi:ℂ)/((1:ℂ)/4) = ((4*Real.pi:ℝ):ℂ) := by push_cast; ring
    rw [h]
    have hpow : (↑(4*Real.pi) : ℂ)^(1/2:ℂ) = (Real.sqrt (4*Real.pi):ℂ) := by
      rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
      norm_num
    rw [hpow]
    have hs : Real.sqrt (4*Real.pi) = 2*Real.sqrt Real.pi := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
    rw [hs]
    push_cast
    have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
    have hπ2 : (Real.sqrt Real.pi:ℂ)^2 = Real.pi := by exact_mod_cast Real.sq_sqrt Real.pi_pos.le
    have he : -((x:ℂ)^2)/(2*(1/2)) = -(-(x:ℂ))^2/(4*(1/4)) := by ring
    rw [he,← mul_assoc]
    congr 1
    rw [← hπ2,pow_two]
    field_simp
    <;> ring

theorem actual_density_fourier (n : ℕ) (hn : 0<n) (x : ℝ) :
    (∫ u : ℝ, inverseSite x u * charFun (normalizedSumLaw n) u) =
      ((2*Real.pi*trueDensity n x:ℝ):ℂ) := by
  let f (u y : ℝ) : ℂ := inverseSite (x-y) u * Complex.exp (-((u:ℂ)^2)/4)
  have hnorm (z : ℝ × ℝ) : ‖f z.1 z.2‖ = Real.exp (-z.1^2/4) := by
    unfold f
    rw [norm_mul,norm_inverseSite,one_mul,Complex.norm_exp]
    rw [←Complex.ofReal_pow,←Complex.ofReal_neg,←Complex.ofReal_ofNat,←Complex.ofReal_div]
    rfl
  have hint : Integrable (fun z : ℝ×ℝ => f z.1 z.2) (volume.prod (residualLaw n)) := by
    have hG : Integrable (fun u : ℝ => Real.exp (-u^2/4)) volume := by
      convert integrable_exp_neg_mul_sq (show (0:ℝ)<1/4 by norm_num) using 1
      ext u
      congr 1
      ring
    apply Integrable.mono' (hG.comp_fst _) (by unfold f inverseSite; fun_prop)
    exact Filter.Eventually.of_forall fun z => (hnorm z).le
  have e (u : ℝ) :
      inverseSite x u * charFun (normalizedSumLaw n) u = ∫ y, f u y ∂residualLaw n := by
    rw [normalizedSum_is_smoothed_residual n hn,charFun_conv,charFun_gaussianReal,charFun_apply_real]
    have C : Complex.exp ((u:ℂ)*0*Complex.I - (↑((1/2:ℝ≥0)):ℂ)*u^2/2) =
        Complex.exp (-((u:ℂ)^2)/4) := by push_cast; congr 1 <;> ring
    simp only [Complex.ofReal_zero]
    rw [C,← mul_assoc,← integral_const_mul]
    congr 1
    funext y
    unfold f inverseSite
    rw [mul_right_comm,← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [e]
  rw [integral_integral_swap hint]
  simp_rw [f,half_gaussian_exact_inverse,Complex.ofReal_mul,integral_const_mul,integral_complex_ofReal]
  rfl

end HermiteGap
