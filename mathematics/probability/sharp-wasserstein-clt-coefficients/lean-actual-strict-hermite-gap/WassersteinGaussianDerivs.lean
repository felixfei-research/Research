import WassersteinFourierPrimitive
import WassersteinFourierBound

open MeasureTheory ProbabilityTheory Set Filter
open scoped MeasureTheory ENNReal NNReal Topology
noncomputable section
namespace HermiteGap
set_option maxHeartbeats 1400000

theorem standardGaussian_exact_inverse (x : ℝ) :
    invIntegral gaussChar x = ((2*Real.pi*gaussianPDFReal 0 1 x:ℝ):ℂ) := by
  have H := fourierIntegral_gaussian (b := (1:ℂ)/2) (by norm_num) (-(x:ℂ))
  convert H using 1
  · unfold invIntegral
    congr 1
    funext u
    unfold inverseSite gaussChar
    congr 1 <;> congr 1 <;> ring
  · rw [gaussianPDFReal_def]
    simp only [sub_zero,NNReal.coe_one,mul_one]
    push_cast
    have hh : (Real.pi:ℂ)/((1:ℂ)/2) = ((2*Real.pi:ℝ):ℂ) := by push_cast; ring
    rw [hh]
    have hpow : (↑(2*Real.pi) : ℂ)^(1/2:ℂ) = (Real.sqrt (2*Real.pi):ℂ) := by
      rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]; norm_num
    rw [hpow]
    have hπ : (Real.sqrt (2*Real.pi) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by positivity : 0<2*Real.pi)).ne'
    have hπ2 : (Real.sqrt (2*Real.pi):ℂ)^2 = 2*Real.pi := by
      exact_mod_cast Real.sq_sqrt (by positivity : 0≤2*Real.pi)
    have he : -((x:ℂ)^2)/2 = -(-(x:ℂ))^2/(4*(1/2)) := by ring
    rw [he,← mul_assoc]
    congr 1
    rw [← hπ2,pow_two]
    field_simp

theorem gaussian_pdf_deriv (x : ℝ) :
    HasDerivAt (gaussianPDFReal 0 1) (-x*gaussianPDFReal 0 1 x) x := by
  rw [gaussianPDFReal_def]
  simp only [sub_zero,NNReal.coe_one,mul_one]
  have hp := (hasDerivAt_pow 2 x).neg.div_const 2
  have h := (hp.exp.const_mul ((Real.sqrt (2*Real.pi))⁻¹))
  convert h using 1
  norm_num
  ring

theorem frequency_gauss_integrable (k : ℕ) :
    Integrable (fun u : ℝ => iFreq u ^ k * gaussChar u) volume := by
  have hi : Integrable (fun u : ℝ => |u|^k * Real.exp (-(1/2:ℝ)*u^2)) volume := by
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1/2) (s := (k:ℝ))
      (by norm_num) (by exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k))
    simpa [Real.norm_eq_abs,abs_mul,abs_pow,Real.abs_exp] using h.abs
  refine hi.mono' (by unfold iFreq gaussChar; fun_prop) ?_
  exact Filter.Eventually.of_forall fun u => by
    rw [norm_mul,norm_pow,gaussChar_norm]
    simp only [iFreq,norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    ring_nf
    exact le_rfl

theorem invIntegral_freq_gaussian (k : ℕ) :
    HasDerivAt (invIntegral (fun u => iFreq u ^ k * gaussChar u))
      (invIntegral (fun u => iFreq u ^ (k+1) * gaussChar u) x) x := by
  have h : freqDerivative (fun u => iFreq u ^ k * gaussChar u) =
      (fun u => iFreq u ^ (k+1) * gaussChar u) := by
    funext u
    unfold freqDerivative
    rw [pow_succ',mul_assoc]
  rw [← h]
  exact invIntegral_deriv _ (frequency_gauss_integrable k) (by rw [h]; exact frequency_gauss_integrable _) x

end HermiteGap
